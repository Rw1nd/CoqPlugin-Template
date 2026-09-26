(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_make_black
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9ef642238f0d.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.

Lemma rb_elements_aux_make_black :
  forall (V : Type) (t : tree V) (acc : list (key * V)),
    elements_aux (make_black t) acc = elements_aux t acc.
Proof.
  intros V t acc.
  destruct t; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma rb_elements_make_black :
  forall (V : Type) (t : tree V),
    elements (make_black t) = elements t.
Proof.
  intros V t.
  unfold elements.
  apply rb_elements_aux_make_black.
Qed.

End CoqLoad_9ef642238f0d.
