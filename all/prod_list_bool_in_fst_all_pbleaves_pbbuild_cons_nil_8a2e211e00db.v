(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbbuild_singleton_contains_leaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a2e211e00db.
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
Corollary pbbuild_singleton_contains_leaf :
  forall x : A * list bool, In (fst x) (all_pbleaves (pbbuild empty [x])).
Proof.
  intro x.
  rewrite pbbuild_singleton_all_pbleaves.
  simpl.
  auto.
Qed.

End PBTreeFacts.
End CoqLoad_8a2e211e00db.
