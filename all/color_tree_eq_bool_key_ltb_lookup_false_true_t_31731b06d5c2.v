(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_lookup_node_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_31731b06d5c2.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_lookup_node_right :
  forall (V : Type) (d : V) (x : key)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ltb x k = false ->
    ltb k x = true ->
    lookup d x (T c l k v r) = lookup d x r.
Proof.
  intros.
  simpl.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_31731b06d5c2.
