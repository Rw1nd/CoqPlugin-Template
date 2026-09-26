(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbbuild_singleton_inpb_leaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_348b187c72ae.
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

Lemma map_fst_prefix_false_pair :
  forall l : list (A * list bool),
    map fst (map prefix_false_pair l) = map fst l.
Proof.
  induction l as [|[a bits] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma map_fst_prefix_true_pair :
  forall l : list (A * list bool),
    map fst (map prefix_true_pair l) = map fst l.
Proof.
  induction l as [|[a bits] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Theorem map_fst_compute_pbcode :
  forall t : pbtree A, map fst (compute_pbcode t) = all_pbleaves t.
Proof.
  induction t as [a|t IH|t IH|l IHl r IHr]; simpl.
  - reflexivity.
  - rewrite map_fst_prefix_false_pair.
    exact IH.
  - rewrite map_fst_prefix_true_pair.
    exact IH.
  - rewrite map_app.
    rewrite map_fst_prefix_false_pair.
    rewrite map_fst_prefix_true_pair.
    rewrite IHl, IHr.
    reflexivity.
Qed.

Lemma compute_pbcode_pbadd_from_empty_leaf :
  forall a : A, forall bits : list bool,
    compute_pbcode (pbadd empty a (pbleaf empty) bits) = [(a, bits)].
Proof.
  intros a bits.
  induction bits as [|b bits IH]; simpl.
  - reflexivity.
  - destruct b; simpl; rewrite IH; reflexivity.
Qed.

Lemma all_pbleaves_pbadd_from_empty_leaf :
  forall a : A, forall bits : list bool,
    all_pbleaves (pbadd empty a (pbleaf empty) bits) = [a].
Proof.
  intros a bits.
  rewrite <- (map_fst_compute_pbcode (pbadd empty a (pbleaf empty) bits)).
  rewrite compute_pbcode_pbadd_from_empty_leaf.
  reflexivity.
Qed.

Corollary pbbuild_singleton_all_pbleaves :
  forall x : A * list bool, all_pbleaves (pbbuild empty [x]) = [fst x].
Proof.
  intros [a bits].
  simpl.
  apply all_pbleaves_pbadd_from_empty_leaf.
Qed.


(* Extracted target lemma. *)
Corollary pbbuild_singleton_inpb_leaf :
  forall x : A * list bool, inpb (pbleaf (fst x)) (pbbuild empty [x]).
Proof.
  intro x.
  apply all_pbleaves_inpb_leaf.
  rewrite pbbuild_singleton_all_pbleaves.
  simpl.
  auto.
Qed.

End PBTreeFacts.
End CoqLoad_348b187c72ae.
