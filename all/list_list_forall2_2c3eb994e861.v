(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_list_forall2_impl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c3eb994e861.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_list_forall2_impl:
  forall A B (P Q: A -> B -> Prop),
    (forall x y, P x y -> Q x y) ->
    forall l1 l2, list_forall2 P l1 l2 -> list_forall2 Q l1 l2.
Proof.
  intros A B P Q HP l1 l2 H.
  induction H; constructor; auto.
Qed.

End CoqLoad_2c3eb994e861.
