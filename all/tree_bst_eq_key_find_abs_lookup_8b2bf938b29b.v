(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_find_Abs_lookup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8b2bf938b29b.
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

Lemma searchtree_in_list_keys :
  forall V (lst : list (key * V)) k v,
    In (k, v) lst ->
    In k (list_keys lst).
Proof.
  intros V lst.
  induction lst as [| [k' v'] lst IH]; intros k v Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst. simpl. left. reflexivity.
    + simpl. right. apply (IH k v). exact Hin.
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

Lemma searchtree_bound_false_lookup :
  forall V (d : V) k (t : tree V),
    bound k t = false ->
    lookup d k t = d.
Proof.
  intros V d k t.
  induction t as [| l IHl x vx r IHr]; intros Hb; simpl in *.
  - reflexivity.
  - destruct (k <? x) eqn:Hlt.
    + apply IHl. exact Hb.
    + destruct (k >? x) eqn:Hgt.
      * apply IHr. exact Hb.
      * discriminate.
Qed.

Theorem searchtree_elements_complete : elements_complete_spec.
Admitted.

Theorem searchtree_elements_correct : elements_correct_spec.
Admitted.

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

Lemma searchtree_bound_list_keys_iff :
  forall V (d : V) k (t : tree V),
    BST t ->
    bound k t = true <-> In k (list_keys (elements t)).
Proof.
  intros V d k t HBST.
  split.
  - intro Hb.
    eapply searchtree_in_list_keys.
    eapply searchtree_elements_complete; eauto.
  - intro Hin.
    destruct (searchtree_in_list_keys_inv V (elements t) k Hin) as [v HIn].
    pose proof (searchtree_elements_correct V k v d t HBST HIn) as [Hb _].
    exact Hb.
Admitted.

Lemma searchtree_find_update_eq :
  forall V (d v : V) k (m : partial_map V),
    SearchTree.find d k (update m k v) = v.
Proof.
  intros V d v k m.
  unfold SearchTree.find, update, t_update.
  rewrite Nat.eqb_refl.
  reflexivity.
Qed.

Lemma searchtree_find_update_neq :
  forall V (d v : V) k1 k2 (m : partial_map V),
    k1 <> k2 ->
    SearchTree.find d k2 (update m k1 v) = SearchTree.find d k2 m.
Proof.
  intros V d v k1 k2 m Hneq.
  unfold SearchTree.find, update, t_update.
  destruct (k1 =? k2) eqn:Heq.
  - apply Nat.eqb_eq in Heq.
    exfalso; apply Hneq; exact Heq.
  - simpl. reflexivity.
Qed.

Lemma searchtree_find_map_of_list_in :
  forall V (d v : V) k el,
    NoDup (list_keys el) ->
    In (k, v) el ->
    SearchTree.find d k (map_of_list el) = v.
Proof.
  intros V d v k el Hnd.
  induction el as [| [k' v'] el IH]; intros Hin; simpl in *.
  - contradiction.
  - inversion Hnd as [| a l Hnotin Hnd']; subst a l.
    simpl in Hin.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst.
      apply searchtree_find_update_eq.
    + assert (k <> k') as Hneq.
      { intro Heq.
        subst k'.
        apply Hnotin.
        apply searchtree_in_list_keys with (v := v).
        exact Hin. }
      rewrite searchtree_find_update_neq by (symmetry; exact Hneq).
      apply IH; [exact Hnd' | exact Hin].
Qed.

Lemma searchtree_find_map_of_list_notin :
  forall V (d : V) k el,
    ~ In k (list_keys el) ->
    SearchTree.find d k (map_of_list el) = d.
Proof.
  intros V d k el Hnotin.
  induction el as [| [k' v'] el IH]; simpl in *.
  - reflexivity.
  - assert (k <> k') as Hneq.
    { intro Heq. apply Hnotin. subst. simpl. left. reflexivity. }
    assert (~ In k (list_keys el)) as Hnotin'.
    { intro Hin. apply Hnotin. simpl. right. exact Hin. }
    rewrite searchtree_find_update_neq by (symmetry; exact Hneq).
    apply IH. exact Hnotin'.
Qed.


(* Extracted target lemma. *)
Theorem searchtree_find_Abs_lookup :
  forall V (d : V) k (t : tree V),
    BST t ->
    SearchTree.find d k (Abs t) = lookup d k t.
Proof.
  intros V d k t HBST.
  unfold Abs.
  destruct (bound k t) eqn:Hb.
  - apply searchtree_find_map_of_list_in.
    + apply searchtree_list_keys_nodup_elements. exact HBST.
    + eapply searchtree_elements_complete; eauto.
  - rewrite (searchtree_find_map_of_list_notin
               V d k (elements t)).
    + symmetry. apply searchtree_bound_false_lookup. exact Hb.
    + intro Hin.
      pose proof ((proj2 (searchtree_bound_list_keys_iff V d k t HBST)) Hin) as Hb'.
      congruence.
Qed.

End CoqLoad_8b2bf938b29b.
