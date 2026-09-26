(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_state_stack_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a28aed1106a.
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

Lemma user_match_states_state_stacks:
  forall prog n s f sp pc rs m s' tf sp' pc' rs' m',
    @match_states prog n (State s f sp pc rs m)
                         (State s' tf sp' pc' rs' m') ->
    list_forall2 (@match_stackframes prog) s s'.
Proof.
  intros prog n s f sp pc rs m s' tf sp' pc' rs' m' H.
  inversion H; subst; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_match_states_state_stack_length:
  forall prog n s f sp pc rs m s' tf sp' pc' rs' m',
    @match_states prog n (State s f sp pc rs m)
                         (State s' tf sp' pc' rs' m') ->
    length s = length s'.
Proof.
  intros prog n s f sp pc rs m s' tf sp' pc' rs' m' H.
  eapply user_list_forall2_length.
  eapply user_match_states_state_stacks; eauto.
Qed.

End CoqLoad_9a28aed1106a.
