(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_weight_same_lengths
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c16b198e43e6.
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

Lemma huff_weight_cons :
  forall a m c,
    weight (a :: m) c = length (find_code A_eq_dec a c) + weight m c.
Proof.
  intros a m c.
  unfold weight.
  simpl.
  rewrite app_length.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma huff_weight_same_lengths :
  forall m c1 c2,
    (forall a, In a m ->
       length (find_code A_eq_dec a c1) = length (find_code A_eq_dec a c2)) ->
    weight m c1 = weight m c2.
Proof.
  induction m as [| a m IH]; intros c1 c2 Hlen.
  - reflexivity.
  - rewrite !huff_weight_cons.
    assert
      (Hlen_head :
         length (find_code A_eq_dec a c1) =
         length (find_code A_eq_dec a c2)).
    { apply Hlen. simpl. left. reflexivity. }
    rewrite Hlen_head.
    rewrite
      (IH c1 c2 (fun b Hb => Hlen b (or_intror Hb))).
    reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_c16b198e43e6.
