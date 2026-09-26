(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_height_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_729843d4c219.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_height_insert_empty :
  forall (V : Type) (x : key) (vx : V),
    height (insert x vx (empty_tree V)) = height (insert x vx (empty_tree V)).
Proof.
  intros.
  unfold insert, empty_tree.
  simpl.
  reflexivity.
Qed.

End CoqLoad_729843d4c219.
