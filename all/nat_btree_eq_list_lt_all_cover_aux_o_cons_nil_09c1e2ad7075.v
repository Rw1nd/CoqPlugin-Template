(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: all_cover_aux_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_09c1e2ad7075.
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


(* Extracted target lemma. *)
Lemma all_cover_aux_singleton :
  forall n t, 0 < n -> all_cover_aux [t] n = [t].
Proof.
  intros n t Hn.
  destruct n as [|n].
  - simpl in Hn. lia.
  - simpl. reflexivity.
Qed.

End CoverSection.
End CoqLoad_09c1e2ad7075.
