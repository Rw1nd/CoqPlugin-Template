(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_RB_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d1e71c29447.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_RB_insert_empty :
  forall (V : Type) (x : key) (vx : V) (c : color),
    RB (insert x vx (empty_tree V)) c 1.
Proof.
  intros.
  unfold insert, empty_tree.
  simpl.
  constructor; constructor.
Qed.

End CoqLoad_4d1e71c29447.
