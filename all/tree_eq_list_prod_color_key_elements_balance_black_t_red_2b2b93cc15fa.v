(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_balance_left_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2b2b93cc15fa.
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

Lemma rb_elements_node_app :
  forall (V : Type)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    elements (T c l k v r) = elements l ++ [(k, v)] ++ elements r.
Proof.
  intros.
  rewrite rb_elements_node.
  reflexivity.
Qed.

Lemma rb_balance_black_left_left :
  forall (V : Type) (a b c d : tree V)
         (x y z : key) (vx vy vz : V),
    balance Black (T Red (T Red a x vx b) y vy c) z vz d =
    T Red (T Black a x vx b) y vy (T Black c z vz d).
Proof.
  intros.
  unfold balance.
  destruct a; destruct b; simpl; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma rb_elements_balance_left_left :
  forall (V : Type) (a b c d : tree V)
         (x y z : key) (vx vy vz : V),
    elements (balance Black (T Red (T Red a x vx b) y vy c) z vz d) =
    elements (T Black (T Red (T Red a x vx b) y vy c) z vz d).
Proof.
  intros.
  rewrite rb_balance_black_left_left.
  repeat rewrite rb_elements_node_app.
  repeat rewrite app_assoc.
  reflexivity.
Qed.

End CoqLoad_2b2b93cc15fa.
