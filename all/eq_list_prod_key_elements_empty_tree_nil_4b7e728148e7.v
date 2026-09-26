(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_empty_tree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b7e728148e7.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_elements_empty_tree :
  forall (V : Type),
    elements (empty_tree V) = [].
Proof.
  reflexivity.
Qed.

End CoqLoad_4b7e728148e7.
