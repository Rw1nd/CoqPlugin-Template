(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_weight_permutation
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a2a8fc4d607.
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
Lemma huff_weight_permutation :
  forall m1 m2 c,
    Permutation m1 m2 ->
    weight m1 c = weight m2 c.
Proof.
  intros m1 m2 c Hperm.
  induction Hperm.
  - reflexivity.
  - rewrite !huff_weight_cons.
    rewrite IHHperm.
    reflexivity.
  - rewrite !huff_weight_cons.
    lia.
  - rewrite IHHperm1.
    rewrite IHHperm2.
    reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_3a2a8fc4d607.
