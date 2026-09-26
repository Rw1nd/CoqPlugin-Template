(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_load_after_simplify_store
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2df3bca84452.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_load_after_simplify_store :
  forall chunk,
    simplify_load (simplify_store chunk) = simplify_store chunk.
Proof.
  destruct chunk; reflexivity.
Qed.

End CoqLoad_2df3bca84452.
