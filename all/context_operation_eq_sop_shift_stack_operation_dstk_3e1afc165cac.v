(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sop_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3e1afc165cac.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sop_unfold:
  forall ctx op,
    sop ctx op = shift_stack_operation (dstk ctx) op.
Proof.
  reflexivity.
Qed.

End CoqLoad_3e1afc165cac.
