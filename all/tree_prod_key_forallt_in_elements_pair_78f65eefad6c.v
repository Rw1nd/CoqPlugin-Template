(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_ForallT_elements
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_78f65eefad6c.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From VFA Require Import Perm.

From VFA Require Import Maps.

From VFA Require Import Sort.

From VFA Require Import SearchTree.

From Stdlib Require Import List.

From Stdlib Require Import PeanoNat.

From Stdlib Require Import Lia.

Import ListNotations.


(* Extracted target lemma. *)
Lemma searchtree_ForallT_elements :
  forall V (P : key -> V -> Prop) (t : tree V) k v,
    ForallT P t ->
    In (k, v) (elements t) ->
    P k v.
Proof.
  intros V P t.
  induction t as [| l IHl x vx r IHr]; intros k v HFor Hin; simpl in *.
  - contradiction.
  - destruct HFor as [Hx [Hl Hr]].
    apply in_app_or in Hin.
    destruct Hin as [Hinl | Hinmr].
    + apply IHl with (k := k) (v := v); assumption.
    + simpl in Hinmr.
      destruct Hinmr as [Hroot | Hinr].
      * inversion Hroot; subst. exact Hx.
      * apply IHr with (k := k) (v := v); assumption.
Qed.

End CoqLoad_78f65eefad6c.
