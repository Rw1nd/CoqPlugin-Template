(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_restrict_code_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b4618cc45a22.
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
Lemma huff_restrict_code_nil :
  forall c,
    restrict_code [] c = [].
Proof.
  intros c.
  unfold restrict_code.
  simpl.
  reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_b4618cc45a22.
