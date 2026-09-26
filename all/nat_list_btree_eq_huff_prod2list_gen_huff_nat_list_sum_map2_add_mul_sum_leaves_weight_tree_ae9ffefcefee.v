(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_prod2list_as_sum_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ae9ffefcefee.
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

Lemma huff_fold_left_plus_nat_list_sum_eq :
  forall l a,
    fold_left plus l a = a + huff_nat_list_sum l.
Proof.
  induction l as [|x l IH]; intros a; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. ring.
Qed.

Definition huff_cost_at_depth (a : nat) (t : btree A) : nat :=
  a * sum_leaves f t + weight_tree f t.

Definition huff_prod2list_gen
  (g : A -> nat) (l1 : list nat) (l2 : list (btree A)) : nat :=
  fold_left plus
    (map2 (fun a b => a * sum_leaves g b + weight_tree g b) l1 l2) 0.

Let prod2list := huff_prod2list_gen f.

Lemma huff_prod2list_gen_as_sum_eq :
  forall g l1 l2,
    huff_prod2list_gen g l1 l2 =
    huff_nat_list_sum
      (map2 (fun a b => a * sum_leaves g b + weight_tree g b) l1 l2).
Proof.
  intros g l1 l2.
  unfold huff_prod2list_gen.
  rewrite huff_fold_left_plus_nat_list_sum_eq.
  simpl.
  ring.
Qed.


(* Extracted target lemma. *)
Lemma huff_prod2list_as_sum_eq :
  forall l1 l2,
    prod2list l1 l2 =
    huff_nat_list_sum
      (map2 (fun a b => a * sum_leaves f b + weight_tree f b) l1 l2).
Proof.
  intros l1 l2.
  unfold prod2list.
  apply huff_prod2list_gen_as_sum_eq.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_ae9ffefcefee.
