(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_aux_make_black
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_31c77d37b67b.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_elements_aux_make_black :
  forall (V : Type) (t : tree V) (acc : list (key * V)),
    elements_aux (make_black t) acc = elements_aux t acc.
Proof.
  intros V t acc.
  destruct t; reflexivity.
Qed.

End CoqLoad_31c77d37b67b.
