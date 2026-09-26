(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_node
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_03727182b7f0.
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
Lemma rb_elements_node :
  forall (V : Type)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    elements (T c l k v r) = elements l ++ (k, v) :: elements r.
Proof.
  intros.
  unfold elements.
  simpl.
  rewrite rb_elements_aux_app.
  reflexivity.
Qed.

End CoqLoad_03727182b7f0.
