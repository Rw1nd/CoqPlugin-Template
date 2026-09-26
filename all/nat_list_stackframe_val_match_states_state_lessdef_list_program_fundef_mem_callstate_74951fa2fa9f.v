(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_call_args
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_74951fa2fa9f.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_call_args:
  forall prog n s f args m s' tf args' m',
    @match_states prog n (Callstate s f args m)
                         (Callstate s' tf args' m') ->
    Val.lessdef_list args args'.
Proof.
  intros prog n s f args m s' tf args' m' H.
  inversion H; subst; auto.
Qed.

End CoqLoad_74951fa2fa9f.
