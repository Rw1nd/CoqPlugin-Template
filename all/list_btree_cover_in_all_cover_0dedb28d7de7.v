(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: all_cover_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0dedb28d7de7.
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

Lemma perm_middle :
  forall (x : X) l1 l2, Permutation (x :: l1 ++ l2) (l1 ++ x :: l2).
Proof.
  intros x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - apply Permutation_refl.
  - eapply Permutation_trans.
    + apply perm_swap.
    + apply perm_skip. exact (IH l2).
Qed.

Lemma insertions_complete_split :
  forall (x : X) l1 l2, In (l1 ++ x :: l2) (insertions x (l1 ++ l2)).
Proof.
  intros x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - destruct l2 as [|b l2]; simpl.
    + left. reflexivity.
    + left. reflexivity.
  - right. apply in_map. exact (IH l2).
Qed.

Lemma all_permutations_complete :
  forall l p, Permutation p l -> In p (all_permutations l).
Proof.
  induction l as [|x xs IH]; intros p Hp; simpl.
  - destruct p as [|a p'].
    + left. reflexivity.
    + exfalso.
      apply Permutation_length in Hp. simpl in Hp. discriminate.
  - assert (Hin : In x p).
    {
      eapply Permutation_in.
      - apply Permutation_sym. exact Hp.
      - simpl. auto.
    }
    apply in_split in Hin.
    destruct Hin as [l1 [l2 Heq]]. subst p.
    apply in_flat_map.
    exists (l1 ++ l2). split.
    + apply IH.
      assert (Htmp : Permutation (x :: l1 ++ l2) (x :: xs)).
      {
        eapply Permutation_trans.
        - apply perm_middle.
        - exact Hp.
      }
      apply Permutation_cons_inv in Htmp.
      exact Htmp.
    + apply insertions_complete_split.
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

Lemma all_cover_aux_complete :
  forall n l t, cover l t -> length l <= n -> In t (all_cover_aux l n).
Proof.
  intros n l t Hc.
  revert n.
  induction Hc as [u | l1 l2 t1 t2 t3 Hp Hsub IH]; intros n Hlen.
  - destruct n as [|n].
    + simpl in Hlen. lia.
    + simpl. auto.
  - destruct n as [|n].
    + apply Permutation_length in Hp. simpl in Hp, Hlen. lia.
    + simpl.
      apply in_flat_map.
      exists (t1 :: t2 :: l2). split.
      * apply all_permutations_complete.
        apply Permutation_sym. exact Hp.
      * simpl.
        apply IH.
        simpl.
        apply Permutation_length in Hp. simpl in Hp, Hlen. lia.
Qed.


(* Extracted target lemma. *)
Lemma all_cover_complete :
  forall l t, cover l t -> In t (all_cover l).
Proof.
  intros l t Hc.
  unfold all_cover.
  apply all_cover_aux_complete with (l := l).
  - exact Hc.
  - lia.
Qed.

End CoverSection.
End CoqLoad_0dedb28d7de7.
