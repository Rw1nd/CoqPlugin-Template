(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_make_black_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5aba372766b0.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ForallT_make_black_iff :
  forall (V : Type) (P : key -> V -> Prop) (t : tree V),
    ForallT P (make_black t) <-> ForallT P t.
Proof.
  intros V P t.
  destruct t; simpl; tauto.
Qed.

End CoqLoad_5aba372766b0.
