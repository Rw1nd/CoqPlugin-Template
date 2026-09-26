(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_node_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_74c51d45d9ce.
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


(* Extracted target lemma. *)
Lemma rb_elements_node_app :
  forall (V : Type)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    elements (T c l k v r) = elements l ++ [(k, v)] ++ elements r.
Proof.
  intros.
  rewrite rb_elements_node.
  reflexivity.
Qed.

End CoqLoad_74c51d45d9ce.
