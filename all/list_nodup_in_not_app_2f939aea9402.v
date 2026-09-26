(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_NoDup_app_disjoint
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2f939aea9402.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From VFA Require Import Perm.

From VFA Require Import Maps.

From VFA Require Import Sort.

From VFA Require Import SearchTree.

From Stdlib Require Import List.

From Stdlib Require Import PeanoNat.

From Stdlib Require Import Lia.

Import ListNotations.


(* Extracted target lemma. *)
Lemma searchtree_NoDup_app_disjoint :
  forall X (l1 l2 : list X),
    NoDup l1 ->
    NoDup l2 ->
    (forall x, In x l1 -> ~ In x l2) ->
    NoDup (l1 ++ l2).
Proof.
  intros X l1 l2 H1.
  induction H1 as [| x l Hnotin Hnodup IH]; intros H2 Hdisj.
  - simpl. exact H2.
  - simpl. constructor.
    + intro Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hinl | Hin2].
      * apply Hnotin. exact Hinl.
      * apply (Hdisj x).
        -- simpl. left. reflexivity.
        -- exact Hin2.
    + apply IH.
      * exact H2.
      * intros y Hy.
        apply Hdisj.
        -- simpl. right. exact Hy.
Qed.

End CoqLoad_2f939aea9402.
