(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_NearlyRB_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc23d804fdb0.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_NearlyRB_nonempty :
  forall (V : Type) (t : tree V) (n : nat),
    NearlyRB t n ->
    exists (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
      t = T c l k v r.
Proof.
  intros V t n H.
  inversion H; subst.
  - exists Red, l, k, v, r.
    reflexivity.
  - exists Black, l, k, v, r.
    reflexivity.
Qed.

End CoqLoad_cc23d804fdb0.
