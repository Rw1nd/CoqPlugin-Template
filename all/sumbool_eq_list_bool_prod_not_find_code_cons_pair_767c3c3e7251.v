(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_find_code_cons_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_767c3c3e7251.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Code Frequency ISort UniqueKey.

From Coq Require Import Lists.List Arith Lia Bool.

Import ListNotations.

Section HuffmanFacts.

Variable A : Type.

Variable A_eq_dec : forall a b : A, {a = b} + {a <> b}.

Definition weight (m : list A) (c : code A) : nat :=
  length (encode A_eq_dec c m).

Definition restrict_code (m : list A) (c : code A) : code A :=
  map (fun x => (fst x, find_code A_eq_dec (fst x) c))
      (frequency_list A_eq_dec m).


(* Extracted target lemma. *)
Lemma huff_find_code_cons_eq :
  forall a bits c,
    find_code A_eq_dec a ((a, bits) :: c) = bits.
Proof.
  intros a bits c.
  simpl.
  destruct (A_eq_dec a a) as [H | H].
  - reflexivity.
  - exfalso. apply H. reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_767c3c3e7251.
