(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_prod2list_singleton_leaf_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c627b053bd3f.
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

Lemma huff_prod2list_gen_nil_l_eq :
  forall g l2,
    huff_prod2list_gen g nil l2 = 0.
Proof.
  intros g l2.
  unfold huff_prod2list_gen.
  simpl.
  reflexivity.
Qed.

Lemma huff_prod2list_gen_cons_cons_eq :
  forall g a l1 t l2,
    huff_prod2list_gen g (a :: l1) (t :: l2) =
    a * sum_leaves g t + weight_tree g t + huff_prod2list_gen g l1 l2.
Proof.
  intros g a l1 t l2.
  rewrite huff_prod2list_gen_as_sum_eq.
  rewrite huff_prod2list_gen_as_sum_eq.
  simpl.
  reflexivity.
Qed.

Lemma huff_prod2list_nil_l_eq :
  forall l2,
    prod2list nil l2 = 0.
Proof.
  intros l2.
  unfold prod2list.
  apply huff_prod2list_gen_nil_l_eq.
Qed.

Lemma huff_prod2list_cons_cons_eq :
  forall a l1 t l2,
    prod2list (a :: l1) (t :: l2) =
    a * sum_leaves f t + weight_tree f t + prod2list l1 l2.
Proof.
  intros a l1 t l2.
  unfold prod2list.
  apply huff_prod2list_gen_cons_cons_eq.
Qed.

Lemma huff_prod2list_singleton_eq :
  forall a t,
    prod2list (a :: nil) (t :: nil) = huff_cost_at_depth a t.
Proof.
  intros a t.
  rewrite huff_prod2list_cons_cons_eq.
  rewrite huff_prod2list_nil_l_eq.
  unfold huff_cost_at_depth.
  ring.
Qed.


(* Extracted target lemma. *)
Lemma huff_prod2list_singleton_leaf_eq :
  forall a x,
    prod2list (a :: nil) (leaf x :: nil) = a * f x.
Proof.
  intros a x.
  rewrite huff_prod2list_singleton_eq.
  unfold huff_cost_at_depth.
  simpl.
  ring.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_c627b053bd3f.
