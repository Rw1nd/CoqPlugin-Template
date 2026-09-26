(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_stackframes_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fceca488cc30.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.

Lemma user_list_forall2_length:
  forall A B (P: A -> B -> Prop) l1 l2,
    list_forall2 P l1 l2 ->
    length l1 = length l2.
Proof.
  intros A B P l1 l2 H.
  induction H; simpl; congruence.
Qed.


(* Extracted target lemma. *)
Lemma user_match_stackframes_length:
  forall prog s s',
    list_forall2 (@match_stackframes prog) s s' ->
    length s = length s'.
Proof.
  intros.
  eapply user_list_forall2_length; eauto.
Qed.

End CoqLoad_fceca488cc30.
