(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: distinct_pbleaves_pbleaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f34196629bbf.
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
Lemma distinct_pbleaves_pbleaf :
  forall a : A, distinct_pbleaves (pbleaf a).
Proof.
  intros a t0 t1 t2 Hnode H01 H02.
  inversion Hnode.
Qed.

End PBTreeFacts.
End CoqLoad_f34196629bbf.
