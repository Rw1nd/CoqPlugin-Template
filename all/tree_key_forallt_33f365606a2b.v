(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_impl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33f365606a2b.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ForallT_impl :
  forall (V : Type) (P Q : key -> V -> Prop) (t : tree V),
    ForallT P t ->
    (forall k v, P k v -> Q k v) ->
    ForallT Q t.
Proof.
  intros V P Q t.
  induction t as [| c l IHl k v r IHr]; intros Ht Himp; simpl in *.
  - exact I.
  - destruct Ht as [Hk [Hl Hr]].
    repeat split.
    + apply Himp; exact Hk.
    + apply IHl; assumption.
    + apply IHr; assumption.
Qed.

End CoqLoad_33f365606a2b.
