(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: prefixed_false_true_disjoint
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c9abf9a1f45.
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
Lemma prefixed_false_true_disjoint :
  forall (l1 l2 : list (list bool)) (x : list bool),
    In x (map (fun bs => false :: bs) l1) ->
    In x (map (fun bs => true :: bs) l2) ->
    False.
Proof.
  intros l1 l2 x Hf Ht.
  apply in_map_iff in Hf.
  apply in_map_iff in Ht.
  destruct Hf as [u [Hu _]].
  destruct Ht as [v [Hv _]].
  rewrite <- Hu in Hv.
  discriminate.
Qed.

End PBTreeFacts.
End CoqLoad_3c9abf9a1f45.
