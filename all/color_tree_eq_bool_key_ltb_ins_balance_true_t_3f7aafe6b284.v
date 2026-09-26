(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ins_node_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f7aafe6b284.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ins_node_left :
  forall (V : Type) (x : key) (vx : V)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ltb x k = true ->
    ins x vx (T c l k v r) = balance c (ins x vx l) k v r.
Proof.
  intros.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_3f7aafe6b284.
