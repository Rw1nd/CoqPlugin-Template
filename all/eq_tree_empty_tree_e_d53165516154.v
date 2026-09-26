(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_empty_tree_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d53165516154.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_empty_tree_eq :
  forall (V : Type), empty_tree V = E.
Proof.
  reflexivity.
Qed.

End CoqLoad_d53165516154.
