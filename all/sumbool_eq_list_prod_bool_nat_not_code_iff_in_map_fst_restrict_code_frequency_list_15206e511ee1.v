(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_in_keys_restrict_code_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15206e511ee1.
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

Lemma huff_map_fst_map_code :
  forall (B : Type) (f : A -> list bool) (l : list (A * B)),
    map fst (map (fun x => (fst x, f (fst x))) l) = map fst l.
Proof.
  intros B f l.
  induction l as [| [a b] l IH]; simpl.
  - reflexivity.
  - rewrite IH.
    reflexivity.
Qed.

Lemma huff_map_fst_restrict_code :
  forall m c,
    map fst (restrict_code m c) = map fst (frequency_list A_eq_dec m).
Proof.
  intros m c.
  unfold restrict_code.
  apply (huff_map_fst_map_code nat (fun a => find_code A_eq_dec a c) (frequency_list A_eq_dec m)).
Qed.


(* Extracted target lemma. *)
Lemma huff_in_keys_restrict_code_iff :
  forall m c a,
    In a (map fst (restrict_code m c)) <-> In a (map fst (frequency_list A_eq_dec m)).
Proof.
  intros m c a.
  rewrite huff_map_fst_restrict_code.
  tauto.
Qed.

End HuffmanFacts.
End CoqLoad_15206e511ee1.
