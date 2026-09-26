(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: not_in_compute_pbcode_pbnode_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_261b1d620bf3.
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

Lemma in_map_prefix_false_inv :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) (map prefix_false_pair l) ->
    exists cs, bits = false :: cs /\ In (a, cs) l.
Proof.
  intros l a bits H.
  apply in_map_iff in H.
  destruct H as [[a' cs] [Heq Hin]].
  simpl in Heq.
  inversion Heq; subst.
  exists cs.
  split; auto.
Qed.

Lemma in_map_prefix_true_inv :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) (map prefix_true_pair l) ->
    exists cs, bits = true :: cs /\ In (a, cs) l.
Proof.
  intros l a bits H.
  apply in_map_iff in H.
  destruct H as [[a' cs] [Heq Hin]].
  simpl in Heq.
  inversion Heq; subst.
  exists cs.
  split; auto.
Qed.

Lemma in_compute_pbcode_pbnode_inv :
  forall l r : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode (pbnode l r)) ->
    (exists cs, bits = false :: cs /\ In (a, cs) (compute_pbcode l)) \/
    (exists cs, bits = true :: cs /\ In (a, cs) (compute_pbcode r)).
Proof.
  intros l r a bits H.
  simpl in H.
  apply in_app_iff in H.
  destruct H as [H | H].
  - left.
    change (In (a, bits) (map prefix_false_pair (compute_pbcode l))) in H.
    apply in_map_prefix_false_inv in H.
    exact H.
  - right.
    change (In (a, bits) (map prefix_true_pair (compute_pbcode r))) in H.
    apply in_map_prefix_true_inv in H.
    exact H.
Qed.

Lemma in_compute_pbcode_pbnode_shape :
  forall l r : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode (pbnode l r)) ->
    (exists cs, bits = false :: cs) \/ (exists cs, bits = true :: cs).
Proof.
  intros l r a bits H.
  apply in_compute_pbcode_pbnode_inv in H.
  destruct H as [[cs [Heq _]] | [cs [Heq _]]].
  - left. eauto.
  - right. eauto.
Qed.


(* Extracted target lemma. *)
Lemma not_in_compute_pbcode_pbnode_nil :
  forall l r : pbtree A, forall a : A, ~ In (a, []) (compute_pbcode (pbnode l r)).
Proof.
  intros l r a H.
  apply in_compute_pbcode_pbnode_shape in H.
  destruct H as [[cs Heq] | [cs Heq]];
    discriminate.
Qed.

End PBTreeFacts.
End CoqLoad_261b1d620bf3.
