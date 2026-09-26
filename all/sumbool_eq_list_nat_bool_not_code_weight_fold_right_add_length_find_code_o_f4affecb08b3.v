(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_weight_fold_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f4affecb08b3.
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
Lemma huff_weight_fold_right :
  forall m c,
    weight m c =
    fold_right (fun a acc => length (find_code A_eq_dec a c) + acc) 0 m.
Proof.
  induction m as [| a m IH]; intros c; simpl.
  - unfold weight.
    simpl.
    reflexivity.
  - rewrite huff_weight_cons.
    rewrite IH.
    reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_f4affecb08b3.
