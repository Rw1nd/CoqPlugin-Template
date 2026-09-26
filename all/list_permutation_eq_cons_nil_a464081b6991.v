(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: permutation_to_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a464081b6991.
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


(* Extracted target lemma. *)
Lemma permutation_to_singleton :
  forall (x : X) l, Permutation l [x] -> l = [x].
Proof.
  intros x l H.
  destruct l as [|y l].
  - exfalso.
    apply Permutation_length in H. simpl in H. discriminate.
  - destruct l as [|z l].
    + assert (Hin : In y [x]).
      {
        eapply Permutation_in.
        - exact H.
        - simpl. auto.
      }
      simpl in Hin.
      destruct Hin as [Hy | []].
      subst y. reflexivity.
    + exfalso.
      apply Permutation_length in H. simpl in H. lia.
Qed.

End EnumeratePermutations.
End CoqLoad_a464081b6991.
