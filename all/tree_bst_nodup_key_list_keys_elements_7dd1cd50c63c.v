(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_list_keys_nodup_elements
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7dd1cd50c63c.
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

Lemma searchtree_list_keys_app :
  forall V (l1 l2 : list (key * V)),
    list_keys (l1 ++ l2) = list_keys l1 ++ list_keys l2.
Proof.
  intros V l1 l2.
  unfold list_keys.
  now rewrite map_app.
Qed.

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

Lemma searchtree_ForallT_lt_notin :
  forall V x (t : tree V),
    ForallT (fun y _ => y < x) t ->
    ~ In x (list_keys (elements t)).
Proof.
  intros V x t HFor Hin.
  destruct (searchtree_in_list_keys_inv V (elements t) x Hin)
    as [v HIn].
  pose proof (searchtree_ForallT_elements V (fun y _ => y < x) t x v HFor HIn) as Hlt.
  exfalso.
  exact (Nat.lt_irrefl x Hlt).
Qed.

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

Lemma searchtree_BST_left_right_disjoint :
  forall V (l : tree V) x (vx : V) (r : tree V),
    ForallT (fun y _ => y < x) l ->
    ForallT (fun y _ => y > x) r ->
    disjoint (list_keys (elements l)) (list_keys (elements r)).
Proof.
  intros V l x vx r Hlt Hgt y Hinl Hinr.
  destruct (searchtree_in_list_keys_inv V (elements l) y Hinl) as [vl HInl].
  destruct (searchtree_in_list_keys_inv V (elements r) y Hinr) as [vr HInr].
  pose proof
    (searchtree_ForallT_elements V (fun z _ => z < x) l y vl Hlt HInl)
    as Hylt.
  pose proof
    (searchtree_ForallT_elements V (fun z _ => z > x) r y vr Hgt HInr)
    as Hygt.
  exfalso.
  pose proof (Nat.lt_asymm y x Hylt) as Hcontra.
  exact (Hcontra Hygt).
Qed.

Lemma searchtree_NoDup_app_disjoint :
  forall X (l1 l2 : list X),
    NoDup l1 ->
    NoDup l2 ->
    (forall x, In x l1 -> ~ In x l2) ->
    NoDup (l1 ++ l2).
Proof.
  intros X l1 l2 H1.
  induction H1 as [| x l Hnotin Hnodup IH]; intros H2 Hdisj.
  - simpl. exact H2.
  - simpl. constructor.
    + intro Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hinl | Hin2].
      * apply Hnotin. exact Hinl.
      * apply (Hdisj x).
        -- simpl. left. reflexivity.
        -- exact Hin2.
    + apply IH.
      * exact H2.
      * intros y Hy.
        apply Hdisj.
        -- simpl. right. exact Hy.
Qed.


(* Extracted target lemma. *)
Lemma searchtree_list_keys_nodup_elements :
  forall V (t : tree V),
    BST t ->
    NoDup (list_keys (elements t)).
Proof.
  intros V t HBST.
  induction HBST as [| l x vx r Hlt Hgt HBSTl IHl HBSTr IHr].
  - simpl. constructor.
  - simpl.
    rewrite searchtree_list_keys_app. simpl.
    simpl.
    apply searchtree_NoDup_app_disjoint.
    + exact IHl.
    + constructor.
      * eapply searchtree_ForallT_gt_notin; eauto.
      * exact IHr.
    + intros y HyL HyXR.
      simpl in HyXR.
      destruct HyXR as [Hyx | HyR].
      * subst y.
        eapply searchtree_ForallT_lt_notin; eauto.
      * eapply (searchtree_BST_left_right_disjoint V l x vx r Hlt Hgt y HyL HyR).
Qed.

End CoqLoad_7dd1cd50c63c.
