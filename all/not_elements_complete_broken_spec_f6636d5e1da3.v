(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_not_elements_complete_broken
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f6636d5e1da3.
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
Theorem searchtree_not_elements_complete_broken :
  ~ elements_complete_broken_spec.
Proof.
  intro H.
  specialize (H string 0 EmptyString EmptyString (@E string) BST_E eq_refl).
  simpl in H.
  exact H.
Qed.

End CoqLoad_f6636d5e1da3.
