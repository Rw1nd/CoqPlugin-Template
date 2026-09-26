(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_RB_leaf_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db55bf8cee60.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_RB_leaf_inv :
  forall (V : Type) (c : color) (n : nat),
    RB (E : tree V) c n -> n = 0%nat.
Proof.
  intros V c n H.
  inversion H.
  reflexivity.
Qed.

End CoqLoad_db55bf8cee60.
