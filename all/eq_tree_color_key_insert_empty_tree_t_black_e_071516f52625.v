(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_071516f52625.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_insert_empty :
  forall (V : Type) (x : key) (vx : V),
    insert x vx (empty_tree V) = T Black E x vx E.
Proof.
  reflexivity.
Qed.

End CoqLoad_071516f52625.
