(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_list_keys_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b4c149aad19.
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
Lemma searchtree_list_keys_app :
  forall V (l1 l2 : list (key * V)),
    list_keys (l1 ++ l2) = list_keys l1 ++ list_keys l2.
Proof.
  intros V l1 l2.
  unfold list_keys.
  now rewrite map_app.
Qed.

End CoqLoad_4b4c149aad19.
