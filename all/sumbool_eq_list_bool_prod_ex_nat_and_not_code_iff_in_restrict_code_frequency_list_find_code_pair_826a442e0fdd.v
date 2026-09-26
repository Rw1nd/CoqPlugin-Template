(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_in_restrict_code_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_826a442e0fdd.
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

Lemma huff_in_restrict_code :
  forall m c a n,
    In (a, n) (frequency_list A_eq_dec m) ->
    In (a, find_code A_eq_dec a c) (restrict_code m c).
Proof.
  intros m c a n Hin.
  unfold restrict_code.
  apply in_map_iff.
  exists (a, n).
  split; [reflexivity | exact Hin].
Qed.


(* Extracted target lemma. *)
Lemma huff_in_restrict_code_iff :
  forall m c a bits,
    In (a, bits) (restrict_code m c) <->
    exists n, In (a, n) (frequency_list A_eq_dec m) /\ bits = find_code A_eq_dec a c.
Proof.
  intros m c a bits.
  split.
  - intro Hin.
    unfold restrict_code in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [[a' n] [Heq Hin]].
    simpl in Heq.
    inversion Heq; subst.
    exists n.
    split.
    + exact Hin.
    + reflexivity.
  - intros [n [Hin Hbits]].
    subst bits.
    apply (huff_in_restrict_code m c a n).
    exact Hin.
Qed.

End HuffmanFacts.
End CoqLoad_826a442e0fdd.
