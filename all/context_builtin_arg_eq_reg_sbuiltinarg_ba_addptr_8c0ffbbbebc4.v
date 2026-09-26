(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sbuiltinarg_addptr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8c0ffbbbebc4.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sbuiltinarg_addptr:
  forall ctx a1 a2,
    sbuiltinarg ctx (BA_addptr a1 a2) =
    BA_addptr (sbuiltinarg ctx a1) (sbuiltinarg ctx a2).
Proof.
  reflexivity.
Qed.

End CoqLoad_8c0ffbbbebc4.
