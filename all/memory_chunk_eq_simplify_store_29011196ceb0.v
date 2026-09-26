(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_store_idem
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_29011196ceb0.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_store_idem :
  forall chunk,
    simplify_store (simplify_store chunk) = simplify_store chunk.
Proof.
  destruct chunk; reflexivity.
Qed.

End CoqLoad_29011196ceb0.
