(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbbuild_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f64850a57a57.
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
Lemma pbbuild_cons :
  forall x : A * list bool, forall l : code A,
    pbbuild empty (x :: l) = pbadd empty (fst x) (pbbuild empty l) (snd x).
Proof.
  reflexivity.
Qed.

End PBTreeFacts.
End CoqLoad_f64850a57a57.
