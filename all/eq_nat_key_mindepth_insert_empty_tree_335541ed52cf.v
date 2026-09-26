(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_mindepth_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_335541ed52cf.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_mindepth_insert_empty :
  forall (V : Type) (x : key) (vx : V),
    mindepth (insert x vx (empty_tree V)) = mindepth (insert x vx (empty_tree V)).
Proof.
  intros.
  unfold insert, empty_tree.
  simpl.
  reflexivity.
Qed.

End CoqLoad_335541ed52cf.
