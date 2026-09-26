(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: ptree_mfold_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_014f8a6833b1.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma ptree_mfold_value:
  forall A (f: positive -> A -> mon unit) t s,
    match ptree_mfold f t s with
    | R x _ _ => x
    end = tt.
Proof.
  reflexivity.
Qed.

End CoqLoad_014f8a6833b1.
