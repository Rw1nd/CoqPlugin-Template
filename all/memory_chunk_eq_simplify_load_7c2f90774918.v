(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_load_idem
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c2f90774918.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_load_idem :
  forall chunk,
    simplify_load (simplify_load chunk) = simplify_load chunk.
Proof.
  destruct chunk; reflexivity.
Qed.

End CoqLoad_7c2f90774918.
