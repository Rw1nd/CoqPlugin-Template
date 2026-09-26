(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: sorting_algorithm_length_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a10ebdfa394.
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

Lemma union_comm_ms :
  forall a b : multiset, union a b = union b a.
Proof.
  intros a b.
  extensionality x.
  unfold union.
  lia.
Qed.

Lemma union_assoc_ms :
  forall a b c : multiset,
    union a (union b c) = union (union a b) c.
Proof.
  intros a b c.
  extensionality x.
  unfold union.
  lia.
Qed.

Lemma union_empty_l_ms :
  forall a : multiset, union empty a = a.
Proof.
  intros a.
  extensionality x.
  unfold union, empty.
  lia.
Qed.

Lemma union_cancel_l_ms :
  forall a b c : multiset, union a b = union a c -> b = c.
Proof.
  intros a b c H.
  extensionality x.
  pose proof (f_equal (fun m => m x) H) as Hx.
  unfold union in Hx.
  lia.
Qed.

Lemma contents_app_ms :
  forall l1 l2, contents (l1 ++ l2) = union (contents l1) (contents l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2.
  - simpl. rewrite union_empty_l_ms. reflexivity.
  - simpl. rewrite IH. apply union_assoc_ms.
Qed.

Lemma contents_app_singleton_middle_ms :
  forall l1 x l2,
    contents (l1 ++ x :: l2) = union (singleton x) (contents (l1 ++ l2)).
Proof.
  intros l1 x l2.
  rewrite contents_app_ms.
  simpl.
  rewrite union_assoc_ms.
  rewrite (union_comm_ms (contents l1) (singleton x)).
  rewrite <- union_assoc_ms.
  rewrite <- contents_app_ms.
  reflexivity.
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

Lemma Permutation_cons_append_ms :
  forall (x : value) (l1 l2 : list value),
    Permutation (x :: l1 ++ l2) (l1 ++ x :: l2).
Proof.
  intros x l1.
  induction l1 as [|a l1 IH]; intro l2.
  - simpl. apply Permutation_refl.
  - simpl.
    eapply Permutation_trans.
    + apply perm_swap.
    + apply perm_skip. apply IH.
Qed.

Theorem contents_perm_rev_ms :
  forall l1 l2, contents l1 = contents l2 -> Permutation l1 l2.
Proof.
  induction l1 as [|x xs IH]; intros l2 Hc.
  - destruct l2 as [|y ys].
    + apply Permutation_refl.
    + exfalso.
      pose proof (f_equal (fun m => m y) Hc) as Hy.
      simpl in Hy.
      unfold empty, union, singleton in Hy.
      rewrite Nat.eqb_refl in Hy.
      lia.
  - assert (contents l2 x > 0) as Hx.
    { rewrite <- Hc.
      apply contents_In_gt0_ms.
      left. reflexivity. }
    apply contents_gt0_In_ms in Hx.
    apply in_split in Hx.
    destruct Hx as [l2a [l2b Hl2]].
    subst l2.
    simpl in Hc.
    rewrite contents_app_singleton_middle_ms in Hc.
    apply union_cancel_l_ms in Hc.
    eapply Permutation_trans.
    + apply perm_skip. apply IH. exact Hc.
    + apply Permutation_cons_append_ms.
Qed.

Theorem contents_length_ms :
  forall l1 l2, contents l1 = contents l2 -> length l1 = length l2.
Proof.
  intros l1 l2 Hc.
  apply Permutation_length.
  apply contents_perm_rev_ms.
  exact Hc.
Qed.

Lemma sorting_algorithm_same_contents_ms :
  forall f l, is_a_sorting_algorithm' f -> contents l = contents (f l).
Proof.
  intros f l Hf.
  destruct (Hf l) as [Hc _].
  exact Hc.
Qed.


(* Extracted target lemma. *)
Theorem sorting_algorithm_length_ms :
  forall f l, is_a_sorting_algorithm' f -> length (f l) = length l.
Proof.
  intros f l Hf.
  symmetry.
  apply contents_length_ms.
  apply sorting_algorithm_same_contents_ms.
  exact Hf.
Qed.

End CoqLoad_3a10ebdfa394.
