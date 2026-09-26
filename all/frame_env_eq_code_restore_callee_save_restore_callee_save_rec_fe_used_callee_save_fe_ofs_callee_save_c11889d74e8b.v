(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: restore_callee_save_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c11889d74e8b.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma restore_callee_save_eq :
  forall fe k,
    restore_callee_save fe k =
    restore_callee_save_rec (fe_used_callee_save fe) (fe_ofs_callee_save fe) k.
Proof.
  reflexivity.
Qed.

End CoqLoad_c11889d74e8b.
