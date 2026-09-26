(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_RB_red_not_under_red
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2d14e9994c44.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_RB_red_not_under_red :
  forall (V : Type) (l r : tree V) (k : key) (v : V) (n : nat),
    ~ RB (T Red l k v r) Red n.
Proof.
  intros V l r k v n H.
  inversion H.
Qed.

End CoqLoad_2d14e9994c44.
