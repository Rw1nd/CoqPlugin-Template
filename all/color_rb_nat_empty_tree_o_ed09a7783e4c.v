(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_RB_empty_tree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ed09a7783e4c.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_RB_empty_tree :
  forall (V : Type) (c : color),
    RB (empty_tree V) c 0.
Proof.
  intros.
  constructor.
Qed.

End CoqLoad_ed09a7783e4c.
