(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_list_forall2_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b11104438923.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_list_forall2_cons_inv:
  forall A B (P: A -> B -> Prop) a b l1 l2,
    list_forall2 P (a :: l1) (b :: l2) ->
    P a b /\ list_forall2 P l1 l2.
Proof.
  intros A B P a b l1 l2 H.
  inversion H; subst; auto.
Qed.

End CoqLoad_b11104438923.
