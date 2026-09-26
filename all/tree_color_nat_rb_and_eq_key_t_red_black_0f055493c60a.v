(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_RB_red_parent_black
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f055493c60a.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_RB_red_parent_black :
  forall (V : Type) (l r : tree V) (k : key) (v : V) (c : color) (n : nat),
    RB (T Red l k v r) c n ->
    c = Black /\ RB l Red n /\ RB r Red n.
Proof.
  intros.
  inversion H; subst.
  auto.
Qed.

End CoqLoad_0f055493c60a.
