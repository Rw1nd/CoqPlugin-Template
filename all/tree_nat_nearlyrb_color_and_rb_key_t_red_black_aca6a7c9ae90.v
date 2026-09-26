(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_NearlyRB_red_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aca6a7c9ae90.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_NearlyRB_red_inv :
  forall (V : Type) (l r : tree V) (k : key) (v : V) (n : nat),
    NearlyRB (T Red l k v r) n ->
    RB l Black n /\ RB r Black n.
Proof.
  intros.
  inversion H; subst.
  auto.
Qed.

End CoqLoad_aca6a7c9ae90.
