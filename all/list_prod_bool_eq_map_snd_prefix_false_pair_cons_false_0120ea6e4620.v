(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: map_snd_prefix_false_pair
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0120ea6e4620.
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
Lemma map_snd_prefix_false_pair :
  forall l : list (A * list bool),
    map snd (map prefix_false_pair l) = map (fun bs => false :: bs) (map snd l).
Proof.
  induction l as [|[a bits] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

End PBTreeFacts.
End CoqLoad_0120ea6e4620.
