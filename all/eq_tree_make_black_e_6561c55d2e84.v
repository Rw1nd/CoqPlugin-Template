(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_make_black_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6561c55d2e84.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_make_black_empty :
  forall (V : Type),
    make_black (E : tree V) = E.
Proof.
  reflexivity.
Qed.

End CoqLoad_6561c55d2e84.
