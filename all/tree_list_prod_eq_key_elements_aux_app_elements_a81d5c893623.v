(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_aux_as_elements
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a81d5c893623.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.

Lemma rb_elements_aux_app :
  forall (V : Type) (t : tree V) (acc : list (key * V)),
    elements_aux t acc = elements_aux t [] ++ acc.
Proof.
  intros V t.
  induction t as [| c l IHl k v r IHr]; intros acc; simpl.
  - reflexivity.
  - rewrite (IHl ((k, v) :: elements_aux r acc)).
    rewrite (IHr acc).
    rewrite (IHl ((k, v) :: elements_aux r [])).
    rewrite <- app_assoc.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma rb_elements_aux_as_elements :
  forall (V : Type) (t : tree V) (acc : list (key * V)),
    elements_aux t acc = elements t ++ acc.
Proof.
  intros.
  unfold elements.
  apply rb_elements_aux_app.
Qed.

End CoqLoad_a81d5c893623.
