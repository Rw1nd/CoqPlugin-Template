(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_insert_BST
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c85a009a2e86.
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

Lemma searchtree_key_compare_eq :
  forall k x,
    k <? x = false ->
    k >? x = false ->
    k = x.
Proof.
  intros k x Hlt Hgt.
  apply Nat.ltb_ge in Hlt.
  unfold gtb in Hgt.
  apply Nat.ltb_ge in Hgt.
  lia.
Qed.

Lemma searchtree_ForallT_insert_lt :
  forall V x k v (t : tree V),
    ForallT (fun y _ => y < x) t ->
    k < x ->
    ForallT (fun y _ => y < x) (insert k v t).
Proof.
  intros V x k v t HFor Hkx.
  revert k v HFor Hkx.
  induction t as [| l IHl y vy r IHr]; intros k v HFor Hkx; simpl in *.
  - repeat split; auto.
  - destruct HFor as [Hy [Hl Hr]].
    destruct (k <? y) eqn:Hlt.
    + simpl.
      repeat split; try assumption.
      apply IHl; assumption.
    + destruct (k >? y) eqn:Hgt.
      * simpl.
        repeat split; try assumption.
        apply IHr; assumption.
      * assert (k = y) as ->.
        { apply searchtree_key_compare_eq; assumption. }
        simpl.
        repeat split; try assumption.
Qed.

Lemma searchtree_ForallT_insert_gt :
  forall V x k v (t : tree V),
    ForallT (fun y _ => y > x) t ->
    k > x ->
    ForallT (fun y _ => y > x) (insert k v t).
Proof.
  intros V x k v t HFor Hkx.
  revert k v HFor Hkx.
  induction t as [| l IHl y vy r IHr]; intros k v HFor Hkx; simpl in *.
  - repeat split; auto.
  - destruct HFor as [Hy [Hl Hr]].
    destruct (k <? y) eqn:Hlt.
    + simpl.
      repeat split; try assumption.
      apply IHl; assumption.
    + destruct (k >? y) eqn:Hgt.
      * simpl.
        repeat split; try assumption.
        apply IHr; assumption.
      * assert (k = y) as ->.
        { apply searchtree_key_compare_eq; assumption. }
        simpl.
        repeat split; try assumption.
Qed.


(* Extracted target lemma. *)
Lemma searchtree_insert_BST :
  forall V k v (t : tree V),
    BST t ->
    BST (insert k v t).
Proof.
  intros V k v t HBST.
  induction HBST as [| l x vx r Hlt Hgt HBSTl IHl HBSTr IHr].
  - simpl. constructor; simpl; auto.
  - simpl.
    destruct (k <? x) eqn:Hklt.
    + apply BST_T.
      * apply searchtree_ForallT_insert_lt; auto.
        apply Nat.ltb_lt in Hklt. lia.
      * exact Hgt.
      * exact IHl.
      * exact HBSTr.
    + destruct (k >? x) eqn:Hkgt.
      * apply BST_T.
        -- exact Hlt.
        -- apply searchtree_ForallT_insert_gt; auto.
           unfold gtb in Hkgt.
           apply Nat.ltb_lt in Hkgt.
           lia.
        -- exact HBSTl.
        -- exact IHr.
      * assert (k = x) as ->.
        { apply searchtree_key_compare_eq; assumption. }
        apply BST_T; assumption.
Qed.

End CoqLoad_c85a009a2e86.
