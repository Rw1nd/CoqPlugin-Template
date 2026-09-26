(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: in_compute_pbcode_pbleft
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d6bccb3e31f2.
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


(* Extracted target lemma. *)
Lemma in_compute_pbcode_pbleft :
  forall t : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode t) ->
    In (a, false :: bits) (compute_pbcode (pbleft t)).
Proof.
  intros t a bits H.
  simpl.
  change (In (a, false :: bits) (map prefix_false_pair (compute_pbcode t))).
  apply in_map_prefix_false.
  exact H.
Qed.

End PBTreeFacts.
End CoqLoad_d6bccb3e31f2.
