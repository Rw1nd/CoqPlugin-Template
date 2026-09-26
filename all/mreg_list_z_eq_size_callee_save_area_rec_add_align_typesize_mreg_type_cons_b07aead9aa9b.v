(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: size_callee_save_area_rec_cons_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b07aead9aa9b.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.


(* Extracted target lemma. *)
Lemma size_callee_save_area_rec_cons_user:
  forall r l ofs,
    size_callee_save_area_rec (r :: l) ofs =
    size_callee_save_area_rec l
      (align ofs (AST.typesize (mreg_type r)) + AST.typesize (mreg_type r)).
Proof.
  reflexivity.
Qed.

End CoqLoad_b07aead9aa9b.
