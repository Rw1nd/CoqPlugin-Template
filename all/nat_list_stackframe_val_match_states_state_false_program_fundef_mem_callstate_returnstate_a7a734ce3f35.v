(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_call_return_absurd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a7a734ce3f35.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_call_return_absurd:
  forall prog n s f args m s' v' m',
    @match_states prog n (Callstate s f args m)
                         (Returnstate s' v' m') ->
    False.
Proof.
  intros prog n s f args m s' v' m' H.
  inversion H.
Qed.

End CoqLoad_a7a734ce3f35.
