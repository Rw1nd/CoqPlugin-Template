(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_state_zero_pc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67ad487e1726.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.

Lemma user_match_pc_zero_eq:
  forall f rs m pc pc',
    match_pc f rs m O pc pc' ->
    pc = pc'.
Proof.
  intros f rs m pc pc' H.
  inversion H; reflexivity.
Qed.

Lemma user_match_states_state_pc:
  forall prog n s f sp pc rs m s' tf sp' pc' rs' m',
    @match_states prog n (State s f sp pc rs m)
                         (State s' tf sp' pc' rs' m') ->
    match_pc f rs m n pc pc'.
Proof.
  intros prog n s f sp pc rs m s' tf sp' pc' rs' m' H.
  inversion H; subst; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_match_states_state_zero_pc:
  forall prog s f sp pc rs m s' tf sp' pc' rs' m',
    @match_states prog O (State s f sp pc rs m)
                         (State s' tf sp' pc' rs' m') ->
    pc = pc'.
Proof.
  intros prog s f sp pc rs m s' tf sp' pc' rs' m' H.
  eapply user_match_pc_zero_eq.
  eapply user_match_states_state_pc; eauto.
Qed.

End CoqLoad_67ad487e1726.
