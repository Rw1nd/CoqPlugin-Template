(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_state_regs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0efd0dd216a6.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_state_regs:
  forall prog n s f sp pc rs m s' tf sp' pc' rs' m',
    @match_states prog n (State s f sp pc rs m)
                         (State s' tf sp' pc' rs' m') ->
    regs_lessdef rs rs'.
Proof.
  intros prog n s f sp pc rs m s' tf sp' pc' rs' m' H.
  inversion H; subst; auto.
Qed.

End CoqLoad_0efd0dd216a6.
