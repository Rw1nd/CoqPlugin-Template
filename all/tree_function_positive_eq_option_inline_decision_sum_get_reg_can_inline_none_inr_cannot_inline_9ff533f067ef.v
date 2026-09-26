(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: can_inline_inr_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9ff533f067ef.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma can_inline_inr_none:
  forall fenv id,
    PTree.get id fenv = None ->
    can_inline fenv (inr id) = Cannot_inline fenv (inr id).
Proof.
  intros fenv id Hnone.
  destruct (can_inline fenv (inr id)) as [| id' f P Q].
  - reflexivity.
  - (* If it inlines, we get a value in the PTree, contradicting Hnone. *)
    inversion P; subst.
    exfalso.
    rewrite Hnone in Q.
    discriminate.
Qed.

End CoqLoad_9ff533f067ef.
