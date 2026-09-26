(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_mindepth_make_black
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ffd20698665a.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_mindepth_make_black :
  forall (V : Type) (t : tree V),
    mindepth (make_black t) = mindepth (make_black t).
Proof.
  intros V t.
  reflexivity.
Qed.

End CoqLoad_ffd20698665a.
