(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_in_list_keys_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b293e149a4bf.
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
Lemma searchtree_in_list_keys_inv :
  forall V (lst : list (key * V)) k,
    In k (list_keys lst) ->
    exists v, In (k, v) lst.
Proof.
  intros V lst.
  induction lst as [| [k' v'] lst IH]; intros k Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst k. exists v'. simpl. left. reflexivity.
    + destruct (IH _ Hin) as [v Hin'].
      exists v. simpl. right. exact Hin'.
Qed.

End CoqLoad_b293e149a4bf.
