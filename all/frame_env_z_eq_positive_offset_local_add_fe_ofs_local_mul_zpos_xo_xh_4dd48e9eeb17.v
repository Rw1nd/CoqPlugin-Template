(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: offset_local_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4dd48e9eeb17.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma offset_local_eq :
  forall fe x,
    offset_local fe x = fe_ofs_local fe + 4 * x.
Proof.
  reflexivity.
Qed.

End CoqLoad_4dd48e9eeb17.
