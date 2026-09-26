(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: sorting_algorithm_preserves_In_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a15087b69a8.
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

Lemma contents_eq_In_iff_ms :
  forall l1 l2 x, contents l1 = contents l2 -> (In x l1 <-> In x l2).
Proof.
  intros l1 l2 x Hc.
  split; intro Hin.
  - apply contents_gt0_In_ms.
    rewrite <- Hc.
    apply contents_In_gt0_ms.
    exact Hin.
  - apply contents_gt0_In_ms.
    rewrite Hc.
    apply contents_In_gt0_ms.
    exact Hin.
Qed.

Lemma sorting_algorithm_same_contents_ms :
  forall f l, is_a_sorting_algorithm' f -> contents l = contents (f l).
Proof.
  intros f l Hf.
  destruct (Hf l) as [Hc _].
  exact Hc.
Qed.


(* Extracted target lemma. *)
Theorem sorting_algorithm_preserves_In_ms :
  forall f l x, is_a_sorting_algorithm' f -> (In x l <-> In x (f l)).
Proof.
  intros f l x Hf.
  apply contents_eq_In_iff_ms.
  apply sorting_algorithm_same_contents_ms.
  exact Hf.
Qed.

End CoqLoad_8a15087b69a8.
