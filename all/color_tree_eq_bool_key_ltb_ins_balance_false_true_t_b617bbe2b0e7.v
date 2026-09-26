(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ins_node_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b617bbe2b0e7.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ins_node_right :
  forall (V : Type) (x : key) (vx : V)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ltb x k = false ->
    ltb k x = true ->
    ins x vx (T c l k v r) = balance c l k v (ins x vx r).
Proof.
  intros.
  simpl.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_b617bbe2b0e7.
