(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbadd_contains_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8c55fcb32ab9.
From Coq Require Import List Compare_dec Sorting.Permutation.

From Huffman Require Import AuxLib Code Build ISort UniqueKey PBTree.

Import ListNotations.

Set Implicit Arguments.

Section PBTreeFacts.

Context {A : Type}.

Variable empty : A.

Definition prefix_false_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, false :: b1)
  end.

Definition prefix_true_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, true :: b1)
  end.

Lemma in_map_prefix_false :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) l -> In (a, false :: bits) (map prefix_false_pair l).
Proof.
  intros l a bits H.
  apply (in_map (A:=A * list bool) (B:=A * list bool)
                 prefix_false_pair l (a, bits)).
  exact H.
Qed.

Lemma in_map_prefix_true :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) l -> In (a, true :: bits) (map prefix_true_pair l).
Proof.
  intros l a bits H.
  apply (in_map (A:=A * list bool) (B:=A * list bool)
                 prefix_true_pair l (a, bits)).
  exact H.
Qed.


(* Extracted target lemma. *)
Theorem pbadd_contains_code :
  forall a : A, forall t : pbtree A, forall bits : list bool,
    In (a, bits) (compute_pbcode (pbadd empty a t bits)).
Proof.
  intros a t bits.
  revert t.
  induction bits as [|b bits IH]; intros t; simpl.
  - left.
    reflexivity.
  - destruct b.
    + destruct t as [x|t1|t2|t1 t2]; simpl.
      * change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_true.
        apply IH.
      * apply in_or_app.
        right.
        change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_true.
        apply IH.
      * change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a t2 bits)))).
        apply in_map_prefix_true.
        apply IH.
      * apply in_or_app.
        right.
        change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a t2 bits)))).
        apply in_map_prefix_true.
        apply IH.
    + destruct t as [x|t1|t2|t1 t2]; simpl.
      * change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_false.
        apply IH.
      * change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a t1 bits)))).
        apply in_map_prefix_false.
        apply IH.
      * apply in_or_app.
        left.
        change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_false.
        apply IH.
      * apply in_or_app.
        left.
        change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a t1 bits)))).
        apply in_map_prefix_false.
        apply IH.
Qed.

End PBTreeFacts.
End CoqLoad_8c55fcb32ab9.
