(* Source: extracted_lemmas-gpt/compcert/compcert_41_backend_Tailcallproof.v
   Target lemma: tc_is_return_spec_move_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f8960852ea71.
From compcert Require Import Coqlib Maps Integers AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Registers RTL Conventions Tailcall.

Fixpoint return_measure_rec (n : nat) (c : _) (pc : _) {struct n} : nat :=
  match n with
  | O => O
  | S n' =>
      match c ! pc with
      | Some (Inop s) => S (return_measure_rec n' c s)
      | Some (Iop op args dst s) => S (return_measure_rec n' c s)
      | Some (Ireturn orv) => O
      | _ => O
      end
  end.

Definition return_measure (c : _) (pc : _) : nat :=
  return_measure_rec niter c pc.

Definition measure (x : _) : nat :=
  match x with
  | State s f sp pc rs m =>
      (List.length s * (niter + 2) + return_measure f.(fn_code) pc + 1)%nat
  | Callstate s f args m => 0%nat
  | Returnstate s v m => (List.length s * (niter + 2))%nat
  end.

Inductive is_return_spec (f : function) (pc : node) (r : reg) : Prop :=
  | is_return_none :
      f.(fn_code) ! pc = Some (Ireturn None) ->
      is_return_spec f pc r
  | is_return_some :
      f.(fn_code) ! pc = Some (Ireturn (Some r)) ->
      is_return_spec f pc r
  | is_return_nop :
      forall s,
        f.(fn_code) ! pc = Some (Inop s) ->
        is_return_spec f s r ->
        (return_measure f.(fn_code) s < return_measure f.(fn_code) pc)%nat ->
        is_return_spec f pc r
  | is_return_move :
      forall r' s,
        f.(fn_code) ! pc = Some (Iop Omove (r :: nil) r' s) ->
        is_return_spec f s r' ->
        (return_measure f.(fn_code) s < return_measure f.(fn_code) pc)%nat ->
        is_return_spec f pc r.

Inductive transf_instr_spec (f : function) : instruction -> instruction -> Prop :=
  | transf_instr_default :
      forall i, transf_instr_spec f i i
  | transf_instr_tailcall :
      forall sig ros args res s,
        f.(fn_stacksize) = 0 ->
        is_return_spec f s res ->
        transf_instr_spec f (Icall sig ros args res s) (Itailcall sig ros args).

Inductive match_stackframes : list stackframe -> list stackframe -> Prop :=
  | match_stackframes_nil :
      match_stackframes nil nil
  | match_stackframes_cons :
      forall res sp pc rs f stk rs' stk' ,
        regs_lessdef rs rs' ->
        match_stackframes stk stk' ->
        match_stackframes
          (Stackframe res f (Vptr sp Ptrofs.zero) pc rs :: stk)
          (Stackframe res (transf_function f) (Vptr sp Ptrofs.zero) pc rs' :: stk')
  | match_stackframes_tail :
      forall res sp pc rs f stk stk',
        is_return_spec f pc res ->
        f.(fn_stacksize) = 0 ->
        match_stackframes stk stk' ->
        match_stackframes
          (Stackframe res f (Vptr sp Ptrofs.zero) pc rs :: stk)
          stk'.

Inductive match_states : state -> state -> Prop :=
  | match_states_normal :
      forall s f sp pc rs m s' rs' m',
        match_stackframes s s' ->
        regs_lessdef rs rs' ->
        Mem.extends m m' ->
        match_states
          (State s f (Vptr sp Ptrofs.zero) pc rs m)
          (State s' (transf_function f) (Vptr sp Ptrofs.zero) pc rs' m')
  | match_states_call :
      forall s f args m s' args' m',
        match_stackframes s s' ->
        Val.lessdef_list args args' ->
        Mem.extends m m' ->
        match_states
          (Callstate s f args m)
          (Callstate s' (transf_fundef f) args' m')
  | match_states_return :
      forall s v m s' v' m',
        match_stackframes s s' ->
        Val.lessdef v v' ->
        Mem.extends m m' ->
        match_states
          (Returnstate s v m)
          (Returnstate s' v' m')
  | match_states_interm :
      forall s f sp pc rs m s' v' m' r,
        match_stackframes s s' ->
        is_return_spec f pc r ->
        f.(fn_stacksize) = 0 ->
        Val.lessdef (rs # r) v' ->
        Mem.extends m m' ->
        match_states
          (State s f (Vptr sp Ptrofs.zero) pc rs m)
          (Returnstate s' v' m').

Lemma tc_is_return_spec_cases :
  forall f pc r,
    is_return_spec f pc r ->
    f.(fn_code) ! pc = Some (Ireturn None)
    \/ f.(fn_code) ! pc = Some (Ireturn (Some r))
    \/ (exists s,
          f.(fn_code) ! pc = Some (Inop s) /\
          is_return_spec f s r /\
          (return_measure f.(fn_code) s < return_measure f.(fn_code) pc)%nat)
    \/ (exists r' s,
          f.(fn_code) ! pc = Some (Iop Omove (r :: nil) r' s) /\
          is_return_spec f s r' /\
          (return_measure f.(fn_code) s < return_measure f.(fn_code) pc)%nat).
Proof.
  intros f pc r H.
  inversion H; subst.
  - left. assumption.
  - right. left. assumption.
  - right. right. left. exists s. repeat split; assumption.
  - right. right. right. exists r', s. repeat split; assumption.
Qed.


(* Extracted target lemma. *)
Lemma tc_is_return_spec_move_inv :
  forall f pc r r' s,
    is_return_spec f pc r ->
    f.(fn_code) ! pc = Some (Iop Omove (r :: nil) r' s) ->
    is_return_spec f s r' /\
    (return_measure f.(fn_code) s < return_measure f.(fn_code) pc)%nat.
Proof.
  intros f pc r r' s Hspec Hcode.
  pose proof (tc_is_return_spec_cases f pc r Hspec) as Hcases.
  destruct Hcases as [A | [A | [A | A]]].
  - rewrite Hcode in A. discriminate.
  - rewrite Hcode in A. discriminate.
  - destruct A as [s' [B [C D]]].
    rewrite Hcode in B. discriminate.
  - destruct A as [r'' [s'' [B [C D]]]].
    rewrite Hcode in B. inversion B. subst. split; assumption.
Qed.

End CoqLoad_f8960852ea71.
