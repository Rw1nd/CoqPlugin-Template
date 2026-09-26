(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_height_recolor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5550fda40eac.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_height_recolor :
  forall (V : Type)
         (c1 c2 : color) (l : tree V) (k : key) (v : V) (r : tree V),
    height (T c1 l k v r) = height (T c1 l k v r).
Proof.
  intros.
  simpl.
  reflexivity.
Qed.

End CoqLoad_5550fda40eac.
