(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_find_code_cons_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_12d11c3b504d.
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
Lemma huff_find_code_cons_neq :
  forall a b bits c,
    a <> b ->
    find_code A_eq_dec a ((b, bits) :: c) = find_code A_eq_dec a c.
Proof.
  intros a b bits c Hneq.
  simpl.
  destruct (A_eq_dec a b) as [H | H].
  - exfalso. apply Hneq. exact H.
  - reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_12d11c3b504d.
