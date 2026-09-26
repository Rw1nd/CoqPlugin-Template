(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_map_fst_pair_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_44c00494390f.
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
Lemma rc_map_fst_pair_map :
  forall A B C (l : list (A * B)) (f : A * B -> C),
    map fst (map (fun x => (fst x, f x)) l) = map fst l.
Proof.
  intros A B C l f.
  induction l as [| [a b] t IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

End CoqLoad_44c00494390f.
