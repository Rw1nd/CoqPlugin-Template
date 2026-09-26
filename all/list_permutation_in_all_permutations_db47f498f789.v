(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: all_permutations_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db47f498f789.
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

Lemma perm_middle :
  forall (x : X) l1 l2, Permutation (x :: l1 ++ l2) (l1 ++ x :: l2).
Proof.
  intros x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - apply Permutation_refl.
  - eapply Permutation_trans.
    + apply perm_swap.
    + apply perm_skip. exact (IH l2).
Qed.

Lemma insertions_complete_split :
  forall (x : X) l1 l2, In (l1 ++ x :: l2) (insertions x (l1 ++ l2)).
Proof.
  intros x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - destruct l2 as [|b l2]; simpl.
    + left. reflexivity.
    + left. reflexivity.
  - right. apply in_map. exact (IH l2).
Qed.


(* Extracted target lemma. *)
Lemma all_permutations_complete :
  forall l p, Permutation p l -> In p (all_permutations l).
Proof.
  induction l as [|x xs IH]; intros p Hp; simpl.
  - destruct p as [|a p'].
    + left. reflexivity.
    + exfalso.
      apply Permutation_length in Hp. simpl in Hp. discriminate.
  - assert (Hin : In x p).
    {
      eapply Permutation_in.
      - apply Permutation_sym. exact Hp.
      - simpl. auto.
    }
    apply in_split in Hin.
    destruct Hin as [l1 [l2 Heq]]. subst p.
    apply in_flat_map.
    exists (l1 ++ l2). split.
    + apply IH.
      assert (Htmp : Permutation (x :: l1 ++ l2) (x :: xs)).
      {
        eapply Permutation_trans.
        - apply perm_middle.
        - exact Hp.
      }
      apply Permutation_cons_inv in Htmp.
      exact Htmp.
    + apply insertions_complete_split.
Qed.

End EnumeratePermutations.
End CoqLoad_db47f498f789.
