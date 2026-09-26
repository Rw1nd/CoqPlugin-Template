(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_in_restrict_code_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7765354fa060.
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
Lemma rc_in_restrict_code_iff :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a bits,
    In (a, bits) (restrict_code A_eq_dec m c) <->
    exists n, In (a, n) (frequency_list A_eq_dec m) /\ bits = find_code A_eq_dec a c.
Proof.
  intros A A_eq_dec m c a bits.
  unfold restrict_code.
  split.
  - intro Hin.
    apply in_map_iff in Hin.
    destruct Hin as [[a' n] [Heq Hin]].
    simpl in Heq.
    inversion Heq; subst.
    exists n. split.
    + exact Hin.
    + reflexivity.
  - intros [n [Hin Hbits]].
    apply in_map_iff.
    exists (a, n). split.
    + simpl. rewrite Hbits. reflexivity.
    + exact Hin.
Qed.

End CoqLoad_7765354fa060.
