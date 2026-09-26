(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: cover_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d04246827a3b.
From Huffman Require Export BTree.

From Coq Require Import Sorting.Permutation ArithRing.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Set Implicit Arguments.

Section EnumeratePermutations.

Variable X : Type.

Fixpoint insertions (x : X) (l : list X) : list (list X) :=
  match l with
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: map (cons y) (insertions x ys)
  end.

Fixpoint all_permutations (l : list X) : list (list X) :=
  match l with
  | [] => [[]]
  | x :: xs => flat_map (insertions x) (all_permutations xs)
  end.

End EnumeratePermutations.

Section CoverSection.

Variable A : Type.

Inductive cover : list (btree A) -> btree A -> Prop :=
  | cover_one : forall t, cover [t] t
  | cover_node :
      forall l1 l2 t1 t2 t3,
      Permutation l1 (t1 :: t2 :: l2) ->
      cover (node t1 t2 :: l2) t3 -> cover l1 t3.

Fixpoint all_cover_aux (l : list (btree A)) (n : nat) {struct n} :
  list (btree A) :=
  match n with
  | O => []
  | S n1 =>
      flat_map
        (fun l1 =>
           match l1 with
           | [] => []
           | a :: [] => a :: []
           | a :: b :: l2 => all_cover_aux (node a b :: l2) n1
           end)
        (all_permutations l)
  end.

Definition all_cover l := all_cover_aux l (length l).

Fixpoint btree_eq_dec
  (eqA_dec : forall a b : A, {a = b} + {a <> b})
  (t1 t2 : btree A) {struct t1} : {t1 = t2} + {t1 <> t2}.
Proof.
  decide equality.
Defined.

Lemma cover_length_pos_aux :
  forall l t, cover l t -> 0 < length l.
Proof.
  intros l t Hc.
  induction Hc as [u | l1 l2 t1 t2 t3 Hp Hsub IH].
  - simpl. lia.
  - apply Permutation_length in Hp. simpl in Hp. lia.
Qed.

Lemma cover_nil_false :
  forall t, ~ cover [] t.
Proof.
  intros t H.
  pose proof (cover_length_pos_aux (l := []) (t := t) H) as Hpos.
  simpl in Hpos.
  lia.
Qed.


(* Extracted target lemma. *)
Lemma cover_nonempty :
  forall l t, cover l t -> l <> [].
Proof.
  intros l t Hc Heq.
  subst l.
  apply cover_nil_false in Hc.
  exact Hc.
Qed.

End CoverSection.
End CoqLoad_d04246827a3b.
