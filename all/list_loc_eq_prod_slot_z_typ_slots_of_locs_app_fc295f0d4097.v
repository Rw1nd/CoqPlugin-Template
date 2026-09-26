(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: slots_of_locs_app_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc295f0d4097.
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
Lemma slots_of_locs_app_user:
  forall l1 l2,
    slots_of_locs (l1 ++ l2) = slots_of_locs l1 ++ slots_of_locs l2.
Proof.
  induction l1 as [| a l1 IH]; simpl; intros l2.
  - reflexivity.
  - destruct a; simpl; rewrite IH; reflexivity.
Qed.

End CoqLoad_fc295f0d4097.
