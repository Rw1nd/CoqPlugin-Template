(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_state_return_absurd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54763c7490b0.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_state_return_absurd:
  forall prog n s f sp pc rs m s' v' m',
    @match_states prog n (State s f sp pc rs m)
                         (Returnstate s' v' m') ->
    False.
Proof.
  intros prog n s f sp pc rs m s' v' m' H.
  inversion H.
Qed.

End CoqLoad_54763c7490b0.
