(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_make_black_node
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8779e95f221f.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_make_black_node :
  forall (V : Type) (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    make_black (T c l k v r) = T Black l k v r.
Proof.
  reflexivity.
Qed.

End CoqLoad_8779e95f221f.
