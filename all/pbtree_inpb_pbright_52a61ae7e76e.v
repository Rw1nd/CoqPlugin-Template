(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: inpb_right_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_52a61ae7e76e.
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
Lemma inpb_right_intro :
  forall t t1 : pbtree A, inpb t t1 -> inpb t (pbright t1).
Proof.
  intros t t1 H.
  eapply (inpb_right _ t t1 (pbleaf empty)).
  exact H.
Qed.

End PBTreeFacts.
End CoqLoad_52a61ae7e76e.
