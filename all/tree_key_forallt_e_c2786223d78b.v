(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c2786223d78b.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ForallT_empty :
  forall (V : Type) (P : key -> V -> Prop),
    ForallT P (E : tree V).
Proof.
  intros V P.
  simpl.
  exact I.
Qed.

End CoqLoad_c2786223d78b.
