(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_state_linkorder
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d7b957cfe7e8.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_state_linkorder:
  forall prog n s f sp pc rs m s' tf sp' pc' rs' m',
    @match_states prog n (State s f sp pc rs m)
                         (State s' tf sp' pc' rs' m') ->
    exists cu,
      linkorder cu prog.
Proof.
  intros prog n s f sp pc rs m s' tf sp' pc' rs' m' H.
  inversion H; subst; eauto.
Qed.

End CoqLoad_d7b957cfe7e8.
