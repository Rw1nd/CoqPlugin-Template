(* Source: extracted_lemmas-gpt/VFA/VFA_6_Redblack.v
   Target lemma: rb_ForallT_conj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9f0884a4a982.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From Stdlib Require Import ZArith.

From VFA Require Import Perm.

From VFA Require Import Extract.

From Stdlib Require Import List.

From VFA Require Import Redblack.

Import ListNotations.


(* Extracted target lemma. *)
Lemma rb_ForallT_conj :
  forall (V : Type) (P Q : key -> V -> Prop) (t : tree V),
    ForallT (fun k v => P k v /\ Q k v) t <-> ForallT P t /\ ForallT Q t.
Proof.
  intros V P Q t.
  induction t as [| c l IHl k v r IHr]; simpl.
  - tauto.
  - rewrite IHl, IHr.
    tauto.
Qed.

End CoqLoad_9f0884a4a982.
