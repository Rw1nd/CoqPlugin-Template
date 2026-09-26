(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: map_fst_prefix_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4183856441f3.
From Coq Require Import Sorting.Permutation.

From Huffman Require Import Code BTree Build PBTree2BTree Restrict.

From Coq Require Import Lists.List Arith.Arith Bool.Bool Lia.

Import ListNotations.

Definition prefix_false {A : Type} (v : A * list bool) : A * list bool :=
  match v with
  | (a, bs) => (a, false :: bs)
  end.

Definition prefix_true {A : Type} (v : A * list bool) : A * list bool :=
  match v with
  | (a, bs) => (a, true :: bs)
  end.

Fixpoint leaf_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node l r => leaf_count l + leaf_count r
  end.


(* Extracted target lemma. *)
Lemma map_fst_prefix_true :
  forall (A B : Type) (g : A -> B) (l : list (A * list bool)),
    map (fun x : A * list bool => g (fst x)) (map prefix_true l) =
    map (fun x : A * list bool => g (fst x)) l.
Proof.
  intros A B g l.
  induction l as [| [a bs] l IH].
  - reflexivity.
  - simpl.
    rewrite IH.
    reflexivity.
Qed.

End CoqLoad_4183856441f3.
