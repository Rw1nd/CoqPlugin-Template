(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_find_code_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_52c566a0a6a8.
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

Lemma rc_in_map_fst_pair :
  forall A B (l : list (A * B)) a b,
    In (a, b) l ->
    In a (map fst l).
Proof.
  intros A B l.
  induction l as [| [a' b'] t IH]; intros a b Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst. simpl. auto.
    + simpl. right. apply (IH a b). exact Hin.
Qed.


(* Extracted target lemma. *)
Lemma rc_find_code_in :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b}) a bits (c : code A),
    NoDup (map fst c) ->
    In (a, bits) c ->
    find_code A_eq_dec a c = bits.
Proof.
  intros A A_eq_dec a bits c Hnodup Hin.
  induction c as [| [b bs] t IH]; simpl in *.
  - contradiction.
  - inversion Hnodup as [| ? ? Hnotin Hnodup_t]; subst.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst.
      destruct (A_eq_dec a a); congruence.
    + destruct (A_eq_dec a b) as [Hab | Hneq].
      * subst. exfalso. apply Hnotin. eapply rc_in_map_fst_pair. exact Hin.
      * apply IH; assumption.
Qed.

End CoqLoad_52c566a0a6a8.
