(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_BST_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9bb56d0e29ed.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_BST_insert_empty :
  forall (V : Type) (x : key) (vx : V),
    BST (insert x vx (empty_tree V)).
Proof.
  intros V x vx.
  unfold insert, empty_tree, make_black, ins.
  simpl.
  constructor.
  - simpl; exact I.
  - simpl; exact I.
  - constructor.
  - constructor.
Qed.

End CoqLoad_9bb56d0e29ed.
