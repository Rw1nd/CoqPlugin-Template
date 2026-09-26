(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_node_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6f72bc2da2be.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ForallT_node_iff :
  forall (V : Type) (P : key -> V -> Prop)
         (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ForallT P (T c l k v r) <-> P k v /\ ForallT P l /\ ForallT P r.
Proof.
  intros.
  simpl.
  tauto.
Qed.

End CoqLoad_6f72bc2da2be.
