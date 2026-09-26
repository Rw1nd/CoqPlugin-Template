(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_balance_black_left_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8ddbfeaf0c4c.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_balance_black_left_left :
  forall (V : Type) (a b c d : tree V)
         (x y z : key) (vx vy vz : V),
    balance Black (T Red (T Red a x vx b) y vy c) z vz d =
    T Red (T Black a x vx b) y vy (T Black c z vz d).
Proof.
  intros.
  unfold balance.
  destruct a; destruct b; simpl; reflexivity.
Qed.

End CoqLoad_8ddbfeaf0c4c.
