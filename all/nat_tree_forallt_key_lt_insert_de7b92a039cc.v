(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_ForallT_insert_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_de7b92a039cc.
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


(* Extracted target lemma. *)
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

End CoqLoad_de7b92a039cc.
