(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_find_code_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_13b6389cee5f.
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
Lemma huff_find_code_nil :
  forall a,
    find_code A_eq_dec a [] = [].
Proof.
  intros a.
  reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_13b6389cee5f.
