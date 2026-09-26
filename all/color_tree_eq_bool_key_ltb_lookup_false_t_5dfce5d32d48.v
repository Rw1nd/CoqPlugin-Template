(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_lookup_node_here
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5dfce5d32d48.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_lookup_node_here :
  forall (V : Type) (d : V) (x : key)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ltb x k = false ->
    ltb k x = false ->
    lookup d x (T c l k v r) = v.
Proof.
  intros.
  simpl.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_5dfce5d32d48.
