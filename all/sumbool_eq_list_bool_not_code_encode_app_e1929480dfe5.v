(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_encode_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e1929480dfe5.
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
Lemma huff_encode_app :
  forall c m1 m2,
    encode A_eq_dec c (m1 ++ m2) =
    encode A_eq_dec c m1 ++ encode A_eq_dec c m2.
Proof.
  intros c m1.
  induction m1 as [| a m1 IH]; intro m2; simpl.
  - reflexivity.
  - rewrite IH.
    rewrite app_assoc.
    reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_e1929480dfe5.
