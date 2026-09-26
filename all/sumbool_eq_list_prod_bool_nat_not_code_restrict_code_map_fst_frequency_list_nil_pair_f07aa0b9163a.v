(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_restrict_code_empty_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f07aa0b9163a.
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
Lemma rc_restrict_code_empty_code :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b}) (m : list A),
    restrict_code A_eq_dec m ([] : code A) =
    map (fun x => (fst x, ([] : list bool))) (frequency_list A_eq_dec m).
Proof.
  intros A A_eq_dec m.
  reflexivity.
Qed.

End CoqLoad_f07aa0b9163a.
