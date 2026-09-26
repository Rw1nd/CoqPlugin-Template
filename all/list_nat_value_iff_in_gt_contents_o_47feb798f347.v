(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: contents_In_iff_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47feb798f347.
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


(* Extracted target lemma. *)
Lemma contents_In_iff_ms :
  forall l x, In x l <-> contents l x > 0.
Proof.
  intros l x.
  split.
  - apply contents_In_gt0_ms.
  - apply contents_gt0_In_ms.
Qed.

End CoqLoad_47feb798f347.
