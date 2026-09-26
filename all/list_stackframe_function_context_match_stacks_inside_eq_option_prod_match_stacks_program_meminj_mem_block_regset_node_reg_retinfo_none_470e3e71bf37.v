(* Source: extracted_lemmas-gpt/compcert/compcert_31_backend_Inliningproof.v
   Target lemma: match_stacks_inside_retinfo_none_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_470e3e71bf37.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking Values Memory Globalenvs Events Smallstep.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining Inliningspec.

Require Import Lia.

Open Scope Z_scope.

Definition val_reg_charact (F ctx rs' v r : _) : Prop :=
  (Plt ctx.(mreg) r /\ v = Vundef) \/
  (Ple r ctx.(mreg) /\ Val.inject F v (rs' # (sreg ctx r))).

Definition agree_regs (F ctx rs rs' : _) : Prop :=
  (forall r, Ple r ctx.(mreg) -> Val.inject F (rs # r) (rs' # (sreg ctx r))) /\
  (forall r, Plt ctx.(mreg) r -> rs # r = Vundef).

Definition loc_private (F m m' sp ofs : _) : Prop :=
  Mem.perm m' sp ofs Cur Freeable /\
  (forall b delta,
     F b = Some (sp, delta) ->
     ~ Mem.perm m b (ofs - delta) Max Nonempty).

Definition range_private (F m m' sp lo hi : _) : Prop :=
  forall ofs, lo <= ofs < hi -> loc_private F m m' sp ofs.

Definition measure (S : _) : Z :=
  match S with
  | State _ _ _ _ _ _ => 1%Z
  | Callstate _ _ _ _ => 0%Z
  | Returnstate _ _ _ => 0%Z
  end.

Definition match_prog (prog tprog : _) : Prop :=
  match_program
    (fun cunit f tf => transf_fundef (funenv_program cunit) f = OK tf) eq
    prog tprog.

Inductive match_globalenvs (prog : program) (meminj : meminj) (bound : block) : Prop :=
  | mk_match_globalenvs :
      (forall b, Plt b bound -> meminj b = Some (b, 0)) ->
      (forall b1 b2 delta,
         meminj b1 = Some (b2, delta) -> Plt b2 bound -> b1 = b2) ->
      (forall id b,
         Genv.find_symbol (Genv.globalenv prog) id = Some b -> Plt b bound) ->
      (forall b fd,
         Genv.find_funct_ptr (Genv.globalenv prog) b = Some fd -> Plt b bound) ->
      (forall b gv,
         Genv.find_var_info (Genv.globalenv prog) b = Some gv -> Plt b bound) ->
      match_globalenvs prog meminj bound.

Inductive match_stacks (prog : program) (F : meminj) (m m' : mem) :
  list stackframe -> list stackframe -> block -> Prop :=
  | match_stacks_nil :
      forall bound1 bound,
        match_globalenvs prog F bound1 ->
        Ple bound1 bound ->
        match_stacks prog F m m' nil nil bound
  | match_stacks_cons :
      forall sf sf' sp bound,
        Plt sp bound ->
        match_stacks prog F m m' (sf :: nil) (sf' :: nil) bound
  | match_stacks_untailcall :
      forall sf sf' sp bound,
        Plt sp bound ->
        match_stacks prog F m m' (sf :: nil) (sf' :: nil) bound.

Inductive match_stacks_inside (prog : program) (F : meminj) (m m' : mem)
  : list stackframe -> list stackframe -> function -> context -> block -> regset -> Prop :=
  | match_stacks_inside_base:
      forall stk stk' f' ctx sp' rs',
        match_stacks prog F m m' stk stk' sp' ->
        ctx.(retinfo) = None ->
        ctx.(dstk) = 0 ->
        match_stacks_inside prog F m m' stk stk' f' ctx sp' rs'
  | match_stacks_inside_ret:
      forall stk stk' f' ctx sp' rs' r (RET : ctx.(retinfo) = Some r),
        match_stacks prog F m m' stk stk' sp' ->
        match_stacks_inside prog F m m' stk stk' f' ctx sp' rs'.

Lemma match_stacks_inside_retinfo_none_inv:
  forall prog F m m' stk stk' f' ctx sp' rs',
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs' ->
    ctx.(retinfo) = None ->
    ctx.(dstk) = 0 /\ match_stacks prog F m m' stk stk' sp'.
Proof.
  intros prog F m m' stk stk' f' ctx sp' rs' H.
  destruct H; intros Hret.
  - split; auto.
  - rewrite RET in Hret. discriminate.
Qed.


(* Extracted target lemma. *)
Lemma match_stacks_inside_retinfo_none_stack:
  forall prog F m m' stk stk' f' ctx sp' rs',
    match_stacks_inside prog F m m' stk stk' f' ctx sp' rs' ->
    ctx.(retinfo) = None ->
    match_stacks prog F m m' stk stk' sp'.
Proof.
  intros prog F m m' stk stk' f' ctx sp' rs' H Hret.
  destruct (match_stacks_inside_retinfo_none_inv
              prog F m m' stk stk' f' ctx sp' rs' H Hret) as [A B].
  exact B.
Qed.

End CoqLoad_470e3e71bf37.
