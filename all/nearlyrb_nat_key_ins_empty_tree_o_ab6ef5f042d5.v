(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_NearlyRB_ins_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ab6ef5f042d5.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_NearlyRB_ins_empty :
  forall (V : Type) (x : key) (vx : V),
    NearlyRB (ins x vx (empty_tree V)) 0.
Proof.
  intros.
  unfold empty_tree.
  simpl.
  constructor; constructor.
Qed.

End CoqLoad_ab6ef5f042d5.
