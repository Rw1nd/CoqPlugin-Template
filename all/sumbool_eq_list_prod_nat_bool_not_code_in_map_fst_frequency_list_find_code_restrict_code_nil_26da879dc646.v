(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_find_code_restrict_code_notin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_26da879dc646.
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


(* Extracted target lemma. *)
Lemma huff_find_code_restrict_code_notin :
  forall m c a,
    ~ In a (map fst (frequency_list A_eq_dec m)) ->
    find_code A_eq_dec a (restrict_code m c) = [].
Proof.
  intros m c a Hnotin.
  unfold restrict_code.
  apply (huff_find_code_map_notin nat (fun a0 => find_code A_eq_dec a0 c)
                                    (frequency_list A_eq_dec m) a);
    exact Hnotin.
Qed.

End HuffmanFacts.
End CoqLoad_26da879dc646.
