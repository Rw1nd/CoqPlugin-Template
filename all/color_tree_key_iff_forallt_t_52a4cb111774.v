(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_recolor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_52a4cb111774.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ForallT_recolor :
  forall (V : Type) (P : key -> V -> Prop)
         (c1 c2 : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ForallT P (T c1 l k v r) <-> ForallT P (T c2 l k v r).
Proof.
  intros.
  simpl.
  tauto.
Qed.

End CoqLoad_52a4cb111774.
