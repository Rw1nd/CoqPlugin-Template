(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: max_over_list_app_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a3fbf8af4ab9.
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

Lemma fold_left_app_user:
  forall A B (f : A -> B -> A) l1 l2 acc,
    fold_left f (l1 ++ l2) acc =
    fold_left f l2 (fold_left f l1 acc).
Proof.
  intros A B f l1.
  induction l1 as [| x l1 IH]; intros l2 acc; simpl.
  - reflexivity.
  - apply IH.
Qed.


(* Extracted target lemma. *)
Lemma max_over_list_app_user:
  forall A (valu : A -> Z) l1 l2,
    max_over_list valu (l1 ++ l2) =
    fold_left (fun m x => Z.max m (valu x)) l2 (max_over_list valu l1).
Proof.
  intros A valu l1 l2.
  unfold max_over_list.
  rewrite fold_left_app_user.
  reflexivity.
Qed.

End CoqLoad_a3fbf8af4ab9.
