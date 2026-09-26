(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_ins_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e3b8e0303e9.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_elements_ins_empty :
  forall (V : Type) (x : key) (vx : V),
    elements (ins x vx (empty_tree V)) = [(x, vx)].
Proof.
  intros.
  unfold empty_tree.
  simpl.
  reflexivity.
Qed.

End CoqLoad_8e3b8e0303e9.
