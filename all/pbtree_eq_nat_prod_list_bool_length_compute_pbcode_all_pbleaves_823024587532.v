(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: length_compute_pbcode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_823024587532.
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

Lemma map_fst_prefix_false_pair :
  forall l : list (A * list bool),
    map fst (map prefix_false_pair l) = map fst l.
Proof.
  induction l as [|[a bits] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma map_fst_prefix_true_pair :
  forall l : list (A * list bool),
    map fst (map prefix_true_pair l) = map fst l.
Proof.
  induction l as [|[a bits] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Theorem map_fst_compute_pbcode :
  forall t : pbtree A, map fst (compute_pbcode t) = all_pbleaves t.
Proof.
  induction t as [a|t IH|t IH|l IHl r IHr]; simpl.
  - reflexivity.
  - rewrite map_fst_prefix_false_pair.
    exact IH.
  - rewrite map_fst_prefix_true_pair.
    exact IH.
  - rewrite map_app.
    rewrite map_fst_prefix_false_pair.
    rewrite map_fst_prefix_true_pair.
    rewrite IHl, IHr.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem length_compute_pbcode :
  forall t : pbtree A, length (compute_pbcode t) = length (all_pbleaves t).
Proof.
  intro t.
  rewrite <- (map_fst_compute_pbcode t).
  rewrite map_length.
  reflexivity.
Qed.

End PBTreeFacts.
End CoqLoad_823024587532.
