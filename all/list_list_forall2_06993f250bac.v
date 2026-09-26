(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_list_forall2_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06993f250bac.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_list_forall2_refl:
  forall A (P: A -> A -> Prop),
    (forall x, P x x) ->
    forall l, list_forall2 P l l.
Proof.
  intros A P H l.
  induction l; constructor; auto.
Qed.

End CoqLoad_06993f250bac.
