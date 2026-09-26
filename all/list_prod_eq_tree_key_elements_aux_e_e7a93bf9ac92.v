(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_elements_aux_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e7a93bf9ac92.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_elements_aux_empty :
  forall (V : Type) (acc : list (key * V)),
    elements_aux (V := V) E acc = acc.
Proof.
  reflexivity.
Qed.

End CoqLoad_e7a93bf9ac92.
