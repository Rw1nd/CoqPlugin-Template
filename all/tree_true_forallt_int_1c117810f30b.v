(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1c117810f30b.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ForallT_true :
  forall (V : Type) (t : tree V),
    ForallT (fun _ _ => True) t.
Proof.
  intros V t.
  induction t; simpl; auto.
Qed.

End CoqLoad_1c117810f30b.
