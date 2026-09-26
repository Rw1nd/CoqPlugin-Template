(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: offset_arg_add
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f7d2725a6fae.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma offset_arg_add :
  forall x y,
    offset_arg (x + y) = offset_arg x + 4 * y.
Proof.
  intros.
  unfold offset_arg.
  lia.
Qed.

End CoqLoad_f7d2725a6fae.
