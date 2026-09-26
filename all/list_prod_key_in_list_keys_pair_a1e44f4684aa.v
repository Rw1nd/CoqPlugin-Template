(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_in_list_keys
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a1e44f4684aa.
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
Lemma searchtree_in_list_keys :
  forall V (lst : list (key * V)) k v,
    In (k, v) lst ->
    In k (list_keys lst).
Proof.
  intros V lst.
  induction lst as [| [k' v'] lst IH]; intros k v Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst. simpl. left. reflexivity.
    + simpl. right. apply (IH k v). exact Hin.
Qed.

End CoqLoad_a1e44f4684aa.
