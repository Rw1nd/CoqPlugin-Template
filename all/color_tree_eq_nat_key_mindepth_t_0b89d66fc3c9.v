(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_mindepth_recolor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b89d66fc3c9.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_mindepth_recolor :
  forall (V : Type)
         (c1 c2 : color) (l : tree V) (k : key) (v : V) (r : tree V),
    mindepth (T c1 l k v r) = mindepth (T c1 l k v r).
Proof.
  intros.
  simpl.
  reflexivity.
Qed.

End CoqLoad_0b89d66fc3c9.
