(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_NearlyRB_not_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_227d46f60027.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_NearlyRB_not_empty :
  forall (V : Type) (n : nat),
    ~ NearlyRB (E : tree V) n.
Proof.
  intros V n H.
  inversion H.
Qed.

End CoqLoad_227d46f60027.
