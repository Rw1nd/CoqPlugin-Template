(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_weight_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f0c66bf30b99.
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

Lemma huff_encode_extensional :
  forall c1 c2 m,
    (forall a, In a m -> find_code A_eq_dec a c1 = find_code A_eq_dec a c2) ->
    encode A_eq_dec c1 m = encode A_eq_dec c2 m.
Proof.
  intros c1 c2 m.
  induction m as [| a m IH]; intros Hext; simpl.
  - reflexivity.
  - rewrite Hext.
    + rewrite IH.
      * reflexivity.
      * intros b Hb.
        apply Hext.
        right.
        exact Hb.
    + left.
      reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma huff_weight_extensional :
  forall m c1 c2,
    (forall a, In a m -> find_code A_eq_dec a c1 = find_code A_eq_dec a c2) ->
    weight m c1 = weight m c2.
Proof.
  intros m c1 c2 Hext.
  unfold weight.
  rewrite (huff_encode_extensional c1 c2 m Hext).
  reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_f0c66bf30b99.
