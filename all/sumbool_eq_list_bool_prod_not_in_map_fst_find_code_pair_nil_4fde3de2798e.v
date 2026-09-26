(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_find_code_map_notin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4fde3de2798e.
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
Lemma huff_find_code_map_notin :
  forall (B : Type) (f : A -> list bool) (l : list (A * B)) a,
    ~ In a (map fst l) ->
    find_code A_eq_dec a (map (fun p => (fst p, f (fst p))) l) = [].
Proof.
  intros B f l.
  induction l as [| [b x] l IH]; intros a Hnotin; simpl.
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
End CoqLoad_4fde3de2798e.
