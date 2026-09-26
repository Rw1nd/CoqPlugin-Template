(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_find_code_notin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cda8312202a7.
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
Lemma huff_find_code_notin :
  forall a c,
    ~ In a (map fst c) ->
    find_code A_eq_dec a c = [].
Proof.
  intros a c.
  induction c as [| [b bits] c IH]; intros Hnotin; simpl.
  - reflexivity.
  - destruct (A_eq_dec a b) as [Heq | Hneq].
    + subst b.
      exfalso.
      apply Hnotin.
      simpl.
      left.
      reflexivity.
    + apply IH.
      intro Hin.
      apply Hnotin.
      simpl.
      right.
      exact Hin.
Qed.

End HuffmanFacts.
End CoqLoad_cda8312202a7.
