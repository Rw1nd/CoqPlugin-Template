(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_BST_make_black_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5134dbad87eb.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.

Lemma rb_BST_recolor :
  forall (V : Type)
         (c1 c2 : color) (l : tree V) (k : key) (v : V) (r : tree V),
    BST (T c1 l k v r) ->
    BST (T c2 l k v r).
Proof.
  intros.
  inversion H; subst.
  constructor; assumption.
Qed.


(* Extracted target lemma. *)
Lemma rb_BST_make_black_inv :
  forall (V : Type) (t : tree V),
    BST (make_black t) -> BST t.
Proof.
  intros V t H.
  destruct t as [| c l k v r].
  - constructor.
  - simpl in H.
    apply (rb_BST_recolor V Black c l k v r).
    exact H.
Qed.

End CoqLoad_5134dbad87eb.
