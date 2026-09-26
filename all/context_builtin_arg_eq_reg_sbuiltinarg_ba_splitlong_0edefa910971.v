(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sbuiltinarg_splitlong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0edefa910971.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sbuiltinarg_splitlong:
  forall ctx hi lo,
    sbuiltinarg ctx (BA_splitlong hi lo) =
    BA_splitlong (sbuiltinarg ctx hi) (sbuiltinarg ctx lo).
Proof.
  reflexivity.
Qed.

End CoqLoad_0edefa910971.
