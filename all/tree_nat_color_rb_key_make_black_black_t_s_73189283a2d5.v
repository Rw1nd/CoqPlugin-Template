(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_RB_make_black_black
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_73189283a2d5.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_RB_make_black_black :
  forall (V : Type) (l r : tree V) (k : key) (v : V) (n : nat) (c : color),
    RB l Black n ->
    RB r Black n ->
    RB (make_black (T Black l k v r)) c (S n).
Proof.
  intros.
  simpl.
  constructor; assumption.
Qed.

End CoqLoad_73189283a2d5.
