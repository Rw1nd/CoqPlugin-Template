(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: size_callee_save_area_rec_app_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c3e22d57e8a2.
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
Lemma size_callee_save_area_rec_app_user:
  forall l1 l2 ofs,
    size_callee_save_area_rec (l1 ++ l2) ofs =
    size_callee_save_area_rec l2 (size_callee_save_area_rec l1 ofs).
Proof.
  induction l1 as [| r l1 IH]; simpl; intros l2 ofs.
  - reflexivity.
  - rewrite IH.
    reflexivity.
Qed.

End CoqLoad_c3e22d57e8a2.
