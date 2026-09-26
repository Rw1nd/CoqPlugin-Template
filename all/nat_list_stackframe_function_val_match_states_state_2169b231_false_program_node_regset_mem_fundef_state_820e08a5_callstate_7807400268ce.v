(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_state_call_absurd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7807400268ce.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_state_call_absurd:
  forall prog n s f sp pc rs m s' tf args' m',
    @match_states prog n (State s f sp pc rs m)
                         (Callstate s' tf args' m') ->
    False.
Proof.
  intros prog n s f sp pc rs m s' tf args' m' H.
  inversion H.
Qed.

End CoqLoad_7807400268ce.
