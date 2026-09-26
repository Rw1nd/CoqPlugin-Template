(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: in_compute_pbcode_pbleaf_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e2864790d85b.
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


(* Extracted target lemma. *)
Lemma in_compute_pbcode_pbleaf_inv :
  forall a b : A, forall bits : list bool,
    In (b, bits) (compute_pbcode (pbleaf a)) -> b = a /\ bits = [].
Proof.
  intros a b bits H.
  simpl in H.
  destruct H as [H | H].
  - inversion H; subst.
    auto.
  - contradiction.
Qed.

End PBTreeFacts.
End CoqLoad_e2864790d85b.
