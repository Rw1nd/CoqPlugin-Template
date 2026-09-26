(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_recolor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_037a65696fa1.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_elements_recolor :
  forall (V : Type)
         (c1 c2 : color) (l : tree V) (k : key) (v : V) (r : tree V),
    elements (T c1 l k v r) = elements (T c2 l k v r).
Proof.
  intros.
  unfold elements.
  simpl.
  reflexivity.
Qed.

End CoqLoad_037a65696fa1.
