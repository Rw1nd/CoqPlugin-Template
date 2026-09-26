(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbbuild_singleton_contains_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4056e3420a23.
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

Lemma compute_pbcode_pbadd_from_empty_leaf :
  forall a : A, forall bits : list bool,
    compute_pbcode (pbadd empty a (pbleaf empty) bits) = [(a, bits)].
Proof.
  intros a bits.
  induction bits as [|b bits IH]; simpl.
  - reflexivity.
  - destruct b; simpl; rewrite IH; reflexivity.
Qed.

Theorem pbbuild_singleton_compute_pbcode :
  forall x : A * list bool, compute_pbcode (pbbuild empty [x]) = [x].
Proof.
  intros [a bits].
  simpl.
  apply compute_pbcode_pbadd_from_empty_leaf.
Qed.


(* Extracted target lemma. *)
Corollary pbbuild_singleton_contains_code :
  forall x : A * list bool, In x (compute_pbcode (pbbuild empty [x])).
Proof.
  intro x.
  rewrite pbbuild_singleton_compute_pbcode.
  simpl.
  auto.
Qed.

End PBTreeFacts.
End CoqLoad_4056e3420a23.
