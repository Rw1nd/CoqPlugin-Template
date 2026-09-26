(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: contents_app_singleton_middle_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e64909cb1f00.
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

Lemma contents_app_ms :
  forall l1 l2, contents (l1 ++ l2) = union (contents l1) (contents l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2.
  - simpl. rewrite union_empty_l_ms. reflexivity.
  - simpl. rewrite IH. apply union_assoc_ms.
Qed.


(* Extracted target lemma. *)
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

End CoqLoad_e64909cb1f00.
