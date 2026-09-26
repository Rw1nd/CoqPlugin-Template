(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_length_one_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b010ba8bf50a.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.

Lemma huff_cover_singleton_result :
  forall (A : Type) (t u : btree A),
    cover [t] u -> u = t.
Proof.
  intros A t u Hc.
  remember [t] as l eqn:Hl.
  induction Hc.
  - inversion Hl. reflexivity.
  - inversion Hl; subst.
    pose proof (Permutation_length H) as Hlen.
    simpl in Hlen. discriminate.
Qed.


(* Extracted target lemma. *)
Lemma huff_cover_length_one_list :
  forall (A : Type) (l : list (btree A)) (t : btree A),
    cover l t ->
    length l = 1 ->
    l = [t].
Proof.
  intros A l t Hc Hlen.
  destruct l as [|u l'].
  - simpl in Hlen. discriminate.
  - destruct l' as [|v l''].
    + apply huff_cover_singleton_result in Hc.
      subst t. reflexivity.
    + simpl in Hlen. discriminate.
Qed.

End CoqLoad_b010ba8bf50a.
