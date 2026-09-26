(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_map2_app_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d6e89a1d8dab.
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
Lemma huff_map2_app_eq :
  forall (B C : Type) (g : A -> B -> C) l1 l1' l2 l2',
    length l1 = length l2 ->
    map2 g (app l1 l1') (app l2 l2') = app (map2 g l1 l2) (map2 g l1' l2').
Proof.
  intros B C g l1.
  induction l1 as [|a l1 IH]; intros l1' l2 l2' Hlen; destruct l2 as [|b l2]; simpl in *; try discriminate.
  - reflexivity.
  - injection Hlen as Hlen'.
    simpl.
    rewrite IH by exact Hlen'.
    reflexivity.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_d6e89a1d8dab.
