(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_union_comm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_105d33b20a3f.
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
Lemma searchtree_union_comm :
  forall V (m1 m2 : partial_map V),
    union m1 m2 = union m2 m1.
Proof.
  intros V m1 m2.
  apply functional_extensionality.
  intro k.
  unfold union.
  destruct (m1 k), (m2 k); reflexivity.
Qed.

End CoqLoad_105d33b20a3f.
