(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_return_state_absurd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_29810b2bd906.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_return_state_absurd:
  forall prog n s v m s' tf sp' pc' rs' m',
    @match_states prog n (Returnstate s v m)
                         (State s' tf sp' pc' rs' m') ->
    False.
Proof.
  intros prog n s v m s' tf sp' pc' rs' m' H.
  inversion H.
Qed.

End CoqLoad_29810b2bd906.
