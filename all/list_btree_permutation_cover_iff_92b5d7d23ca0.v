(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: cover_perm_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_92b5d7d23ca0.
From Huffman Require Export BTree.

From Coq Require Import Sorting.Permutation ArithRing.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Set Implicit Arguments.

Section EnumeratePermutations.

Variable X : Type.

Fixpoint insertions (x : X) (l : list X) : list (list X) :=
  match l with
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: map (cons y) (insertions x ys)
  end.

Fixpoint all_permutations (l : list X) : list (list X) :=
  match l with
  | [] => [[]]
  | x :: xs => flat_map (insertions x) (all_permutations xs)
  end.

Lemma permutation_to_singleton :
  forall (x : X) l, Permutation l [x] -> l = [x].
Proof.
  intros x l H.
  destruct l as [|y l].
  - exfalso.
    apply Permutation_length in H. simpl in H. discriminate.
  - destruct l as [|z l].
    + assert (Hin : In y [x]).
      {
        eapply Permutation_in.
        - exact H.
        - simpl. auto.
      }
      simpl in Hin.
      destruct Hin as [Hy | []].
      subst y. reflexivity.
    + exfalso.
      apply Permutation_length in H. simpl in H. lia.
Qed.

End EnumeratePermutations.

Section CoverSection.

Variable A : Type.

Inductive cover : list (btree A) -> btree A -> Prop :=
  | cover_one : forall t, cover [t] t
  | cover_node :
      forall l1 l2 t1 t2 t3,
      Permutation l1 (t1 :: t2 :: l2) ->
      cover (node t1 t2 :: l2) t3 -> cover l1 t3.

Fixpoint all_cover_aux (l : list (btree A)) (n : nat) {struct n} :
  list (btree A) :=
  match n with
  | O => []
  | S n1 =>
      flat_map
        (fun l1 =>
           match l1 with
           | [] => []
           | a :: [] => a :: []
           | a :: b :: l2 => all_cover_aux (node a b :: l2) n1
           end)
        (all_permutations l)
  end.

Definition all_cover l := all_cover_aux l (length l).

Fixpoint btree_eq_dec
  (eqA_dec : forall a b : A, {a = b} + {a <> b})
  (t1 t2 : btree A) {struct t1} : {t1 = t2} + {t1 <> t2}.
Proof.
  decide equality.
Defined.

Lemma cover_perm :
  forall l1 l2 t, Permutation l1 l2 -> cover l1 t -> cover l2 t.
Proof.
  intros l1 l2 t Hperm Hc.
  destruct Hc as [u | l0 l2' t1 t2 u Hp Hsub].
  - assert (l2 = [u]).
    {
      apply permutation_to_singleton.
      apply Permutation_sym. exact Hperm.
    }
    subst l2. apply cover_one.
  - eapply cover_node.
    + eapply Permutation_trans.
      * apply Permutation_sym. exact Hperm.
      * exact Hp.
    + exact Hsub.
Qed.


(* Extracted target lemma. *)
Lemma cover_perm_iff :
  forall l1 l2 t, Permutation l1 l2 -> (cover l1 t <-> cover l2 t).
Proof.
  intros l1 l2 t Hperm.
  split.
  - intro Hc.
    eapply cover_perm; eauto.
  - intro Hc.
    pose proof
      (cover_perm (l1 := l2) (l2 := l1) (t := t) (Permutation_sym Hperm) Hc)
      as Hres.
    exact Hres.
Qed.

End CoverSection.
End CoqLoad_92b5d7d23ca0.
