(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_node_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fed82c7bbaed.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.

Lemma rb_ForallT_node_iff :
  forall (V : Type) (P : key -> V -> Prop)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ForallT P (T c l k v r) <-> P k v /\ ForallT P l /\ ForallT P r.
Proof.
  intros.
  simpl.
  tauto.
Qed.


(* Extracted target lemma. *)
Lemma rb_ForallT_node_inv :
  forall (V : Type) (P : key -> V -> Prop)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ForallT P (T c l k v r) ->
    P k v /\ ForallT P l /\ ForallT P r.
Proof.
  intros.
  apply (proj1 (rb_ForallT_node_iff V P c l k v r)).
  exact H.
Qed.

End CoqLoad_fed82c7bbaed.
