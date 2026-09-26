(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_lookup_recolor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_710d2411e43b.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_lookup_recolor :
  forall (V : Type) (d : V) (x : key)
         (c1 c2 : color) (l : tree V) (k : key) (v : V) (r : tree V),
    lookup d x (T c1 l k v r) = lookup d x (T c2 l k v r).
Proof.
  intros.
  simpl.
  reflexivity.
Qed.

End CoqLoad_710d2411e43b.
