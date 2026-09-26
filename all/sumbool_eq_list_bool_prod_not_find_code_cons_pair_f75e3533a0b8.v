(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_find_code_cons_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f75e3533a0b8.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Code Frequency ISort UniqueKey PBTree2BTree.

From Coq Require Import List.

Import ListNotations.

Definition restrict_code {A : Type}
  (A_eq_dec : forall a b : A, {a = b} + {a <> b})
  (m : list A) (c : code A) : code A :=
  map (fun x => (fst x, find_code A_eq_dec (fst x) c))
    (frequency_list A_eq_dec m).

Arguments restrict_code [A] A_eq_dec m c.


(* Extracted target lemma. *)
Lemma rc_find_code_cons_neq :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b}) a b bits c,
    a <> b ->
    find_code A_eq_dec a ((b, bits) :: c) = find_code A_eq_dec a c.
Proof.
  intros A A_eq_dec a b bits c Hneq.
  simpl.
  destruct (A_eq_dec a b); congruence.
Qed.

End CoqLoad_f75e3533a0b8.
