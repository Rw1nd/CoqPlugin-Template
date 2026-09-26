(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: sorting_algorithm_idempotent_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06852635e203.
From Stdlib Require Import Strings.String.

From Stdlib Require Import FunctionalExtensionality.

From VFA Require Import Perm.

From VFA Require Import Sort.

From Stdlib Require Import Lists.List.

From Stdlib Require Import Arith.Arith.

From Stdlib Require Import Arith.PeanoNat.

From Stdlib Require Import Lia.

From Stdlib Require Import Sorting.Permutation.

Import ListNotations.

Definition value := nat.

Definition multiset := value -> nat.

Definition union (a b : multiset) : multiset := fun x => a x + b x.

Definition empty : multiset := fun x => 0.

Definition singleton (v : value) : multiset :=
  fun x => if x =? v then 1 else 0.

Fixpoint contents (al : list value) : multiset :=
  match al with
  | [] => empty
  | a :: bl => union (singleton a) (contents bl)
  end.

Definition is_a_sorting_algorithm' (f : list nat -> list nat) :=
  forall al, contents al = contents (f al) /\ sorted (f al).

Lemma union_cancel_l_ms :
  forall a b c : multiset, union a b = union a c -> b = c.
Proof.
  intros a b c H.
  extensionality x.
  pose proof (f_equal (fun m => m x) H) as Hx.
  unfold union in Hx.
  lia.
Qed.

Lemma contents_In_gt0_ms :
  forall l x, In x l -> contents l x > 0.
Proof.
  induction l as [|a l IH]; intros x Hin.
  - contradiction.
  - simpl in Hin.
    simpl.
    destruct Hin as [Hx | Hin].
    + subst x.
      unfold union, singleton.
      rewrite Nat.eqb_refl.
      lia.
    + specialize (IH x Hin).
      unfold union, singleton.
      destruct (x =? a); lia.
Qed.

Lemma contents_gt0_In_ms :
  forall l x, contents l x > 0 -> In x l.
Proof.
  induction l as [|a l IH]; intros x Hpos.
  - simpl in Hpos. unfold empty in Hpos. lia.
  - simpl in Hpos.
    unfold union, singleton in Hpos.
    destruct (x =? a) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst x. left. reflexivity.
    + right. apply IH. lia.
Qed.

Lemma sorted_inv_ms :
  forall x y l, sorted (x :: y :: l) -> x <= y /\ sorted (y :: l).
Proof.
  intros x y l Hs.
  inversion Hs; subst.
  split; assumption.
Qed.

Lemma sorted_tail_ms :
  forall x l, sorted (x :: l) -> sorted l.
Proof.
  intros x l Hs.
  destruct l as [|y l'].
  - constructor.
  - apply (proj2 (sorted_inv_ms x y l' Hs)).
Qed.

Lemma sorted_head_le_all_ms :
  forall x l y, sorted (x :: l) -> In y l -> x <= y.
Proof.
  intros x l.
  revert x.
  induction l as [|a l IH]; intros x y Hs Hin.
  - contradiction.
  - simpl in Hin.
    destruct Hin as [Hin | Hin].
    + subst y.
      destruct (sorted_inv_ms x a l Hs) as [Hxa _].
      exact Hxa.
    + destruct (sorted_inv_ms x a l Hs) as [Hxa Hsorted].
      assert (a <= y).
      { apply IH with (x := a); assumption. }
      lia.
Qed.

Theorem sorted_contents_unique_ms :
  forall l1 l2, sorted l1 -> sorted l2 -> contents l1 = contents l2 -> l1 = l2.
Proof.
  induction l1 as [|x xs IH]; intros l2 Hs1 Hs2 Hc.
  - destruct l2 as [|y ys].
    + reflexivity.
    + exfalso.
      pose proof (f_equal (fun m => m y) Hc) as Hy.
      simpl in Hy.
      unfold empty, union, singleton in Hy.
      rewrite Nat.eqb_refl in Hy.
      lia.
  - destruct l2 as [|y ys].
    + exfalso.
      pose proof (f_equal (fun m => m x) Hc) as Hx.
      simpl in Hx.
      unfold empty, union, singleton in Hx.
      rewrite Nat.eqb_refl in Hx.
      lia.
    + assert (Hin_x_l2 : In x (y :: ys)).
      { apply contents_gt0_In_ms.
        rewrite <- Hc.
        apply contents_In_gt0_ms.
        left. reflexivity. }
      assert (Hin_y_l1 : In y (x :: xs)).
      { apply contents_gt0_In_ms.
        rewrite Hc.
        apply contents_In_gt0_ms.
        left. reflexivity. }
      assert (Hxy1 : x <= y).
      { destruct Hin_y_l1 as [Hyx | Hin].
        - subst y. lia.
        - eapply sorted_head_le_all_ms; eauto. }
      assert (Hxy2 : y <= x).
      { destruct Hin_x_l2 as [Hxy | Hin].
        - subst x. lia.
        - eapply sorted_head_le_all_ms; eauto. }
      assert (x = y) by lia.
      subst y.
      f_equal.
      apply IH.
      * apply sorted_tail_ms with (x := x). exact Hs1.
      * apply sorted_tail_ms with (x := x). exact Hs2.
      * apply (union_cancel_l_ms (singleton x)).
        simpl in Hc.
        exact Hc.
Qed.

Lemma sorting_algorithm_same_contents_ms :
  forall f l, is_a_sorting_algorithm' f -> contents l = contents (f l).
Proof.
  intros f l Hf.
  destruct (Hf l) as [Hc _].
  exact Hc.
Qed.

Lemma sorting_algorithm_sorted_ms :
  forall f l, is_a_sorting_algorithm' f -> sorted (f l).
Proof.
  intros f l Hf.
  destruct (Hf l) as [_ Hs].
  exact Hs.
Qed.


(* Extracted target lemma. *)
Theorem sorting_algorithm_idempotent_ms :
  forall f l, is_a_sorting_algorithm' f -> f (f l) = f l.
Proof.
  intros f l Hf.
  apply (sorted_contents_unique_ms (f (f l)) (f l)).
  - apply sorting_algorithm_sorted_ms. exact Hf.
  - apply sorting_algorithm_sorted_ms. exact Hf.
  - symmetry. apply sorting_algorithm_same_contents_ms. exact Hf.
Qed.

End CoqLoad_06852635e203.
