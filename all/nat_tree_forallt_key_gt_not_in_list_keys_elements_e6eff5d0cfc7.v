(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_ForallT_gt_notin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6eff5d0cfc7.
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

Lemma searchtree_in_list_keys_inv :
  forall V (lst : list (key * V)) k,
    In k (list_keys lst) ->
    exists v, In (k, v) lst.
Proof.
  intros V lst.
  induction lst as [| [k' v'] lst IH]; intros k Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst k. exists v'. simpl. left. reflexivity.
    + destruct (IH _ Hin) as [v Hin'].
      exists v. simpl. right. exact Hin'.
Qed.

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


(* Extracted target lemma. *)
Lemma searchtree_ForallT_gt_notin :
  forall V x (t : tree V),
    ForallT (fun y _ => y > x) t ->
    ~ In x (list_keys (elements t)).
Proof.
  intros V x t HFor Hin.
  destruct (searchtree_in_list_keys_inv V (elements t) x Hin)
    as [v HIn].
  pose proof (searchtree_ForallT_elements V (fun y _ => y > x) t x v HFor HIn) as Hgt.
  exfalso.
  exact (Nat.lt_irrefl x Hgt).
Qed.

End CoqLoad_e6eff5d0cfc7.
