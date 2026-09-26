(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_make_black_of_NearlyRB
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c0e63c119b7.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_make_black_of_NearlyRB :
  forall (V : Type) (t : tree V) (n : nat),
    NearlyRB t n ->
    exists m, RB (make_black t) Black m.
Proof.
  intros V t n H.
  inversion H; subst.
  - eexists.
    simpl.
    constructor; eassumption.
  - eexists.
    simpl.
    constructor; eassumption.
Qed.

End CoqLoad_0c0e63c119b7.
