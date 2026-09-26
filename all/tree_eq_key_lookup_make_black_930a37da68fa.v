(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_lookup_make_black
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_930a37da68fa.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_lookup_make_black :
  forall (V : Type) (d : V) (x : key) (t : tree V),
    lookup d x (make_black t) = lookup d x t.
Proof.
  intros V d x t.
  destruct t; reflexivity.
Qed.

End CoqLoad_930a37da68fa.
