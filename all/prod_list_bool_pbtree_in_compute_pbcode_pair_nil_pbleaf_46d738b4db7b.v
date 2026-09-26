(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: in_compute_pbcode_pbleaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_46d738b4db7b.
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
Lemma in_compute_pbcode_pbleaf :
  forall a : A, In (a, []) (compute_pbcode (pbleaf a)).
Proof.
  intro a.
  simpl.
  auto.
Qed.

End PBTreeFacts.
End CoqLoad_46d738b4db7b.
