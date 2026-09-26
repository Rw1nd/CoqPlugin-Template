(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_map2_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b225cbbf53c.
From Coq Require Import ArithRing Sorting.Permutation.

From Huffman Require Export WeightTree Ordered.

From Coq Require Import Lists.List.

Section HuffmanProd2ListLemmas.

Variable A : Type.

Variable f : A -> nat.

Fixpoint huff_nat_list_sum (l : list nat) : nat :=
  match l with
  | nil => 0
  | x :: l' => x + huff_nat_list_sum l'
  end.


(* Extracted target lemma. *)
Lemma huff_map2_ext :
  forall (C : Type) (g h : nat -> btree A -> C) l1 l2,
    (forall a t, g a t = h a t) ->
    map2 g l1 l2 = map2 h l1 l2.
Proof.
  intros C g h l1.
  induction l1 as [|a l1 IH]; intros l2 Hgh; destruct l2 as [|t l2]; simpl; auto.
  rewrite (Hgh a t).
  rewrite IH; auto.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_3b225cbbf53c.
