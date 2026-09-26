(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_state_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2b903702ff48.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_state_function:
  forall prog n s f sp pc rs m s' tf sp' pc' rs' m',
    @match_states prog n (State s f sp pc rs m)
                         (State s' tf sp' pc' rs' m') ->
    exists cu,
      linkorder cu prog /\
      tf = Constprop.transf_function (ValueAnalysis.romem_for cu) f.
Proof.
  intros prog n s f sp pc rs m s' tf sp' pc' rs' m' H.
  inversion H; subst; eauto.
Qed.

End CoqLoad_2b903702ff48.
