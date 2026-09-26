(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: contents_swap_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5ac19d2b8691.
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

Lemma contents_perm_ms :
  forall l1 l2, Permutation l1 l2 -> contents l1 = contents l2.
Proof.
  intros l1 l2 Hperm.
  induction Hperm.
  - reflexivity.
  - simpl. rewrite IHHperm. reflexivity.
  - simpl.
    rewrite union_assoc_ms.
    rewrite (union_comm_ms (singleton y) (singleton x)).
    rewrite <- union_assoc_ms.
    reflexivity.
  - rewrite IHHperm1. exact IHHperm2.
Qed.


(* Extracted target lemma. *)
Lemma contents_swap_ms :
  forall x y l, contents (x :: y :: l) = contents (y :: x :: l).
Proof.
  intros x y l.
  apply contents_perm_ms.
  apply perm_swap.
Qed.

End CoqLoad_5ac19d2b8691.
