(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_weight_lower_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0935957c4c41.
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

Lemma huff_weight_nil :
  forall c,
    weight [] c = 0.
Proof.
  intros c.
  unfold weight.
  simpl.
  reflexivity.
Qed.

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
Lemma huff_weight_lower_bound :
  forall m c k,
    (forall a, In a m -> k <= length (find_code A_eq_dec a c)) ->
    k * length m <= weight m c.
Proof.
  induction m as [| a m IH]; intros c k Hk.
  - simpl.
    rewrite huff_weight_nil.
    rewrite Nat.mul_0_r.
    apply le_n.
  - rewrite huff_weight_cons.
    simpl.
    rewrite Nat.mul_succ_r.
    replace (k * length m + k) with (k + k * length m) by apply Nat.add_comm.
    apply Nat.add_le_mono.
    + apply Hk.
      left.
      reflexivity.
    + apply IH.
      intros b Hb.
      apply Hk.
      right.
      exact Hb.
Qed.

End HuffmanFacts.
End CoqLoad_0935957c4c41.
