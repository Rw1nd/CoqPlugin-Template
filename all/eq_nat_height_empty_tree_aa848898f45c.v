(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_height_empty_tree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aa848898f45c.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_height_empty_tree :
  forall (V : Type),
    height (empty_tree V) = height (empty_tree V).
Proof.
  reflexivity.
Qed.

End CoqLoad_aa848898f45c.
