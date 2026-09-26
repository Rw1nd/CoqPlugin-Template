(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_balance_red
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_155933979675.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_elements_balance_red :
  forall (V : Type) (t1 : tree V) (k : key) (v : V) (t2 : tree V),
    elements (balance Red t1 k v t2) = elements (T Red t1 k v t2).
Proof.
  reflexivity.
Qed.

End CoqLoad_155933979675.
