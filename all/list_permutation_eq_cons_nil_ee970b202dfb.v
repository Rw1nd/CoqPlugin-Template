(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_perm_singleton_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ee970b202dfb.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.


(* Extracted target lemma. *)
Lemma huff_perm_singleton_eq :
  forall (A : Type) (x : A) (l : list A),
    Permutation [x] l -> l = [x].
Proof.
  intros A x l Hperm.
  pose proof (Permutation_length Hperm) as Hlen.
  destruct l as [|y l'].
  - simpl in Hlen. discriminate.
  - destruct l' as [|z l''].
    + assert (Hin : In x [y]).
      {
        eapply Permutation_in.
        - exact Hperm.
        - simpl. auto.
      }
      simpl in Hin. destruct Hin as [Hxy | []]. subst. reflexivity.
    + simpl in Hlen. discriminate.
Qed.

End CoqLoad_ee970b202dfb.
