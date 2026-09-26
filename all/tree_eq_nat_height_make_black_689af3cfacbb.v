(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_height_make_black
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_689af3cfacbb.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_height_make_black :
  forall (V : Type) (t : tree V),
    height (make_black t) = height (make_black t).
Proof.
  intros V t.
  reflexivity.
Qed.

End CoqLoad_689af3cfacbb.
