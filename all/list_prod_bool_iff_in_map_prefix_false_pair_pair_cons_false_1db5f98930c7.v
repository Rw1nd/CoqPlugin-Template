(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: in_map_prefix_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1db5f98930c7.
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

Lemma in_map_prefix_false :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) l -> In (a, false :: bits) (map prefix_false_pair l).
Proof.
  intros l a bits H.
  apply (in_map (A:=A * list bool) (B:=A * list bool)
                 prefix_false_pair l (a, bits)).
  exact H.
Qed.

Lemma in_map_prefix_false_inv :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) (map prefix_false_pair l) ->
    exists cs, bits = false :: cs /\ In (a, cs) l.
Proof.
  intros l a bits H.
  apply in_map_iff in H.
  destruct H as [[a' cs] [Heq Hin]].
  simpl in Heq.
  inversion Heq; subst.
  exists cs.
  split; auto.
Qed.


(* Extracted target lemma. *)
Lemma in_map_prefix_false_iff :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, false :: bits) (map prefix_false_pair l) <-> In (a, bits) l.
Proof.
  intros l a bits.
  split.
  - intro H.
    apply in_map_prefix_false_inv in H.
    destruct H as [cs [Heq Hin]].
    inversion Heq; subst.
    exact Hin.
  - intro H.
    apply in_map_prefix_false.
    exact H.
Qed.

End PBTreeFacts.
End CoqLoad_1db5f98930c7.
