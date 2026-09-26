(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_BST_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b35888fb7f16.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_BST_inv :
  forall (V : Type) (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    BST (T c l k v r) ->
    ForallT (fun k' _ => Abs k' < Abs k) l /\
    ForallT (fun k' _ => Abs k' > Abs k) r /\
    BST l /\ BST r.
Proof.
  intros.
  inversion H; subst.
  repeat split; assumption.
Qed.

End CoqLoad_b35888fb7f16.
