(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: insertions_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9393c2a371e1.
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
Lemma insertions_sound :
  forall x l p, In p (insertions x l) -> Permutation p (x :: l).
Proof.
  intros x l.
  induction l as [|a l IH]; intros p Hp; simpl in Hp.
  - destruct Hp as [Hp | []]. subst p. apply Permutation_refl.
  - destruct Hp as [Hp | Hp].
    + subst p. apply Permutation_refl.
    + apply in_map_iff in Hp.
      destruct Hp as [q [Hqeq Hqin]]. subst p.
      eapply Permutation_trans.
      * apply perm_skip. apply IH. exact Hqin.
      * apply perm_swap.
Qed.

End EnumeratePermutations.
End CoqLoad_9393c2a371e1.
