(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_make_black_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a66e9ec67592.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_make_black_idempotent :
  forall (V : Type) (t : tree V),
    make_black (make_black t) = make_black t.
Proof.
  intros V t.
  destruct t; reflexivity.
Qed.

End CoqLoad_a66e9ec67592.
