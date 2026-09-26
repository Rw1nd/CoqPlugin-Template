(* Source: extracted_lemmas-gpt/compcert/compcert_29_backend_Deadcodeproof.v
   Target lemma: match_states_regular_stack_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_97b977f4017c.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Builtins Globalenvs Events Smallstep.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp Deadcode.

Section DeadcodeProperties.

Variable prog tprog : RTL.program.

Definition ge := Genv.globalenv prog.

Definition eventually := Smallstep.eventually RTL.step RTL.final_state ge.

Definition locset := block -> Z -> Prop.

Definition vanalyze (cu : RTL.program) (f : function) :=
  ValueAnalysis.analyze (romem_for cu) f.

Record magree (m1 m2 : mem) (P : locset) : Prop :=
  mk_magree {
    ma_perm :
      forall b ofs k p, Mem.perm m1 b ofs k p -> Mem.perm m2 b ofs k p;
    ma_perm_inv :
      forall b ofs k p,
        Mem.perm m2 b ofs k p ->
        Mem.perm m1 b ofs k p \/ ~ Mem.perm m1 b ofs Max Nonempty;
    ma_memval :
      forall b ofs,
        Mem.perm m1 b ofs Cur Readable ->
        P b ofs ->
        memval_lessdef
          (ZMap.get ofs (PMap.get b (Mem.mem_contents m1)))
          (ZMap.get ofs (PMap.get b (Mem.mem_contents m2)));
    ma_nextblock :
      Mem.nextblock m2 = Mem.nextblock m1
  }.

Inductive match_stackframes : stackframe -> stackframe -> Prop :=
  | match_stackframes_intro :
      forall res f sp pc e tf te cu an
        (LINK : linkorder cu prog)
        (FUN : transf_function (prog_defmap cu) (romem_for cu) f = OK tf)
        (ANL : analyze f (prog_defmap cu) (vanalyze cu f) = Some an)
        (RES :
           forall v tv,
             Val.lessdef v tv ->
             eagree (e # res <- v) (te # res <- tv)
               (fst
                  (transfer f (prog_defmap cu) (vanalyze cu f) pc an !! pc))),
      match_stackframes
        (Stackframe res f (Vptr sp Ptrofs.zero) pc e)
        (Stackframe res tf (Vptr sp Ptrofs.zero) pc te).

Inductive match_states : state -> state -> Prop :=
  | match_regular_states :
      forall s f sp pc e m ts tf te tm cu an
        (STACKS : list_forall2 match_stackframes s ts)
        (LINK : linkorder cu prog)
        (FUN : transf_function (prog_defmap cu) (romem_for cu) f = OK tf)
        (ANL : analyze f (prog_defmap cu) (vanalyze cu f) = Some an)
        (ENV :
           eagree e te
             (fst
                (transfer f (prog_defmap cu) (vanalyze cu f) pc an !! pc)))
        (MEM :
           magree m tm
             (nlive ge sp
                (snd
                   (transfer f (prog_defmap cu) (vanalyze cu f) pc an !! pc)))),
      match_states
        (State s f (Vptr sp Ptrofs.zero) pc e m)
        (State ts tf (Vptr sp Ptrofs.zero) pc te tm)
  | match_call_states :
      forall s f args m ts tf targs tm cu
        (STACKS : list_forall2 match_stackframes s ts)
        (LINK : linkorder cu prog)
        (FUN : transf_fundef (prog_defmap cu) (romem_for cu) f = OK tf)
        (ARGS : Val.lessdef_list args targs)
        (MEM : Mem.extends m tm),
      match_states
        (Callstate s f args m)
        (Callstate ts tf targs tm)
  | match_return_states :
      forall s v m ts tv tm
        (STACKS : list_forall2 match_stackframes s ts)
        (RES : Val.lessdef v tv)
        (MEM : Mem.extends m tm),
      match_states
        (Returnstate s v m)
        (Returnstate ts tv tm).

Definition match_prog :=
  match_program
    (fun cu f tf => transf_fundef (prog_defmap cu) (romem_for cu) f = OK tf)
    eq prog tprog.

Definition tge := Genv.globalenv tprog.

Lemma list_forall2_cons_left_inv :
  forall (A B : Type) (R : A -> B -> Prop) x l1 l2,
    list_forall2 R (x :: l1) l2 ->
    exists y l2',
      l2 = y :: l2' /\ R x y /\ list_forall2 R l1 l2'.
Proof.
  intros A B R x l1 l2 H.
  inversion H; subst; eexists; eauto.
Qed.

Lemma match_states_regular_inv :
  forall s f sp pc e m ts tf te tm,
    match_states
      (State s f (Vptr sp Ptrofs.zero) pc e m)
      (State ts tf (Vptr sp Ptrofs.zero) pc te tm) ->
    exists cu, exists an,
      list_forall2 match_stackframes s ts /\
      linkorder cu prog /\
      transf_function (prog_defmap cu) (romem_for cu) f = OK tf /\
      analyze f (prog_defmap cu) (vanalyze cu f) = Some an /\
      eagree e te
        (fst
           (transfer f (prog_defmap cu) (vanalyze cu f) pc an !! pc)) /\
      magree m tm
        (nlive ge sp
           (snd
              (transfer f (prog_defmap cu) (vanalyze cu f) pc an !! pc))).
Proof.
  intros s f sp pc e m ts tf te tm H.
  inversion H; subst.
  exists cu, an.
  split; [exact STACKS|].
  split; [exact LINK|].
  split; [exact FUN|].
  split; [exact ANL|].
  split; [exact ENV|].
  exact MEM.
Qed.

Lemma match_states_regular_stackframes :
  forall s f sp pc e m ts tf te tm,
    match_states
      (State s f (Vptr sp Ptrofs.zero) pc e m)
      (State ts tf (Vptr sp Ptrofs.zero) pc te tm) ->
    list_forall2 match_stackframes s ts.
Proof.
  intros s f sp pc e m ts tf te tm H.
  pose proof (match_states_regular_inv s f sp pc e m ts tf te tm H) as Hinv.
  destruct Hinv as [cu [an [Hst [_ [_ [_ [_ _]]]]]]].
  exact Hst.
Qed.


(* Extracted target lemma. *)
Lemma match_states_regular_stack_cons_inv :
  forall sf s f sp pc e m ts tf te tm,
    match_states
      (State (sf :: s) f (Vptr sp Ptrofs.zero) pc e m)
      (State ts tf (Vptr sp Ptrofs.zero) pc te tm) ->
    exists tsf, exists ts',
      ts = tsf :: ts' /\
      match_stackframes sf tsf /\
      list_forall2 match_stackframes s ts'.
Proof.
  intros sf s f sp pc e m ts tf te tm H.
  pose proof (match_states_regular_stackframes (sf :: s) f sp pc e m ts tf te tm H) as Hst.
  pose proof (list_forall2_cons_left_inv _ _ _ sf s ts Hst) as Hinv.
  destruct Hinv as [tsf [ts' [Heq [Hsf Htl]]]].
  exists tsf, ts'.
  auto.
Qed.

End DeadcodeProperties.
End CoqLoad_97b977f4017c.
