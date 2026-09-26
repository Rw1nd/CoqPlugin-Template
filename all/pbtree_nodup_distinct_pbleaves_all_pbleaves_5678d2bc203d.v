(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: distinct_pbleaves_all_pbleaves_NoDup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5678d2bc203d.
From Coq Require Import List Compare_dec Sorting.Permutation.

From Huffman Require Import AuxLib Code Build ISort UniqueKey PBTree.

Import ListNotations.

Set Implicit Arguments.

Section PBTreeFacts.

Context {A : Type}.

Variable empty : A.

Definition prefix_false_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, false :: b1)
  end.

Definition prefix_true_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, true :: b1)
  end.

Lemma all_pbleaves_inpb_leaf :
  forall a : A, forall t : pbtree A, In a (all_pbleaves t) -> inpb (pbleaf a) t.
Proof.
  intros a t.
  induction t as [b|t IH|t IH|t1 IH1 t2 IH2]; simpl.
  - intros [H | H].
    + subst.
      constructor.
    + contradiction.
  - intro H.
    eapply (inpb_left _ (pbleaf a) t (pbleaf empty)).
    apply IH.
    exact H.
  - intro H.
    eapply (inpb_right _ (pbleaf a) t (pbleaf empty)).
    apply IH.
    exact H.
  - intro H.
    apply in_app_iff in H.
    destruct H as [H | H].
    + eapply inpb_node_l.
      apply IH1.
      exact H.
    + eapply inpb_node_r.
      apply IH2.
      exact H.
Qed.

Lemma distinct_pbleaves_pbleft_inv :
  forall t : pbtree A, distinct_pbleaves (pbleft t) -> distinct_pbleaves t.
Proof.
  intros t H t0 t1 t2 Hnode H01 H02.
  apply H with (t0 := t0) (t1 := t1) (t2 := t2); try assumption.
  eapply (inpb_left _ _ _ (pbleaf empty)).
  exact Hnode.
Qed.

Lemma distinct_pbleaves_pbright_inv :
  forall t : pbtree A, distinct_pbleaves (pbright t) -> distinct_pbleaves t.
Proof.
  intros t H t0 t1 t2 Hnode H01 H02.
  apply H with (t0 := t0) (t1 := t1) (t2 := t2); try assumption.
  eapply (inpb_right _ _ _ (pbleaf empty)).
  exact Hnode.
Qed.

Lemma distinct_pbleaves_pbnode_l :
  forall l r : pbtree A, distinct_pbleaves (pbnode l r) -> distinct_pbleaves l.
Proof.
  intros l r H t0 t1 t2 Hnode H01 H02.
  apply H with (t0 := t0) (t1 := t1) (t2 := t2); try assumption.
  eapply inpb_node_l.
  exact Hnode.
Qed.

Lemma distinct_pbleaves_pbnode_r :
  forall l r : pbtree A, distinct_pbleaves (pbnode l r) -> distinct_pbleaves r.
Proof.
  intros l r H t0 t1 t2 Hnode H01 H02.
  apply H with (t0 := t0) (t1 := t1) (t2 := t2); try assumption.
  eapply inpb_node_r.
  exact Hnode.
Qed.

Lemma distinct_pbleaves_pbnode_disjoint :
  forall l r t0 : pbtree A,
    distinct_pbleaves (pbnode l r) -> inpb t0 l -> inpb t0 r -> False.
Proof.
  intros l r t0 H Hl Hr.
  apply (H t0 l r).
  - constructor.
  - exact Hl.
  - exact Hr.
Qed.

Lemma NoDup_app_disjoint :
  forall (X : Type) (l1 l2 : list X),
    NoDup l1 ->
    NoDup l2 ->
    (forall x : X, In x l1 -> In x l2 -> False) ->
    NoDup (l1 ++ l2).
Proof.
  intros X l1 l2 H1 H2 Hdis.
  induction H1 as [|x l1 Hnotin Hnd IH].
  - simpl.
    exact H2.
  - simpl.
    constructor.
    + intro Hin.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      * apply Hnotin.
        exact Hin.
      * eapply Hdis.
        -- left. reflexivity.
        -- exact Hin.
    + apply IH.
      intros y Hy1 Hy2.
      eapply Hdis.
      * right. exact Hy1.
      * exact Hy2.
Qed.


(* Extracted target lemma. *)
Theorem distinct_pbleaves_all_pbleaves_NoDup :
  forall t : pbtree A, distinct_pbleaves t -> NoDup (all_pbleaves t).
Proof.
  induction t as [a|t IH|t IH|l IHl r IHr]; intro Hdistinct; simpl.
  - constructor.
    + intro Hin.
      inversion Hin.
    + constructor.
  - apply IH.
    apply distinct_pbleaves_pbleft_inv.
    exact Hdistinct.
  - apply IH.
    apply distinct_pbleaves_pbright_inv.
    exact Hdistinct.
  - apply (NoDup_app_disjoint (X := A)).
    + apply IHl.
      apply distinct_pbleaves_pbnode_l with (r := r).
      exact Hdistinct.
    + apply IHr.
      apply distinct_pbleaves_pbnode_r with (l := l).
      exact Hdistinct.
    + intros a Ha Hr0.
      eapply distinct_pbleaves_pbnode_disjoint.
      * exact Hdistinct.
      * apply all_pbleaves_inpb_leaf.
        exact Ha.
      * apply all_pbleaves_inpb_leaf.
        exact Hr0.
Qed.

End PBTreeFacts.
End CoqLoad_5678d2bc203d.
