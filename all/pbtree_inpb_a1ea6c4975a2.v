(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: inpb_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a1ea6c4975a2.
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
Lemma inpb_trans :
  forall t1 t2 t3 : pbtree A, inpb t1 t2 -> inpb t2 t3 -> inpb t1 t3.
Proof.
  intros t1 t2 t3 H12 H23.
  induction H23; eauto using inpb_left, inpb_right, inpb_node_l, inpb_node_r.
Qed.

End PBTreeFacts.
End CoqLoad_a1ea6c4975a2.
