(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_call_stack_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ef032941db30.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.

Lemma user_list_forall2_length:
  forall A B (P: A -> B -> Prop) l1 l2,
    list_forall2 P l1 l2 ->
    length l1 = length l2.
Proof.
  intros A B P l1 l2 H.
  induction H; simpl; congruence.
Qed.

Lemma user_match_states_call_stacks:
  forall prog n s f args m s' tf args' m',
    @match_states prog n (Callstate s f args m)
                         (Callstate s' tf args' m') ->
    list_forall2 (@match_stackframes prog) s s'.
Proof.
  intros prog n s f args m s' tf args' m' H.
  inversion H; subst; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_match_states_call_stack_length:
  forall prog n s f args m s' tf args' m',
    @match_states prog n (Callstate s f args m)
                         (Callstate s' tf args' m') ->
    length s = length s'.
Proof.
  intros prog n s f args m s' tf args' m' H.
  eapply user_list_forall2_length.
  eapply user_match_states_call_stacks; eauto.
Qed.

End CoqLoad_ef032941db30.
