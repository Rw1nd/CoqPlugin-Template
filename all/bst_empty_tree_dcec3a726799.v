(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_BST_empty_tree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dcec3a726799.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_BST_empty_tree :
  forall (V : Type),
    BST (empty_tree V).
Proof.
  intros.
  constructor.
Qed.

End CoqLoad_dcec3a726799.
