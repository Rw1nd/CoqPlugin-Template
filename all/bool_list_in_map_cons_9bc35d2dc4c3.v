(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: in_map_cons_bool_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9bc35d2dc4c3.
From Coq Require Import List Compare_dec Sorting.Permutation.

From Huffman Require Import AuxLib Code Build ISort UniqueKey PBTree.

Import ListNotations.

Set Implicit Arguments.

Section PBTreeFacts.

Context {A : Type}.

Variable empty : A.

Definition prefix_false_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, false :: b1)
  end.

Definition prefix_true_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, true :: b1)
  end.


(* Extracted target lemma. *)
Lemma in_map_cons_bool_inv :
  forall (b : bool) (ls : list (list bool)) (x : list bool),
    In (b :: x) (map (fun y => b :: y) ls) -> In x ls.
Proof.
  intros b ls.
  induction ls as [|y ls IH]; intros x H; simpl in H.
  - contradiction.
  - destruct H as [H | H].
    + inversion H; subst.
      left.
      reflexivity.
    + right.
      apply IH.
      exact H.
Qed.

End PBTreeFacts.
End CoqLoad_9bc35d2dc4c3.
