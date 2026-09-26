(* Source: extracted_lemmas-gpt/VFA/VFA_9_Sort.v
   Target lemma: insert_preserves_lower_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ae9184e9abbb.
From VFA Require Import Perm.

Require Import Coq.Arith.Arith.

Require Import Coq.Arith.PeanoNat.

Require Import Coq.Lists.List.

Require Import Coq.Sorting.Permutation.

Require Import Lia.

Import ListNotations.

Inductive sorted : list nat -> Prop :=
  | sorted_nil : sorted []
  | sorted_1 : forall x, sorted [x]
  | sorted_cons :
      forall x y l, x <= y -> sorted (y :: l) -> sorted (x :: y :: l).

Definition is_a_sorting_algorithm (f : list nat -> list nat) :=
  forall al, Permutation al (f al) /\ sorted (f al).

Definition sorted'' (al : list nat) :=
  forall i j, i < j < length al -> nth i al 0 <= nth j al 0.

Definition sorted' (al : list nat) :=
  forall i j iv jv,
    i < j ->
    nth_error al i = Some iv ->
    nth_error al j = Some jv ->
    iv <= jv.

Fixpoint insert (i : nat) (l : list nat) :=
  match l with
  | [] => [i]
  | h :: t => if i <=? h then i :: h :: t else h :: insert i t
  end.

Fixpoint sort (l : list nat) : list nat :=
  match l with
  | [] => []
  | h :: t => insert h (sort t)
  end.

Lemma in_insert :
  forall i x l, In x (insert i l) <-> x = i \/ In x l.
Proof.
  intros i x l.
  induction l as [|a l IH]; simpl.
  - split; intro H.
    + simpl in H.
      destruct H as [H' | Hfalse].
      * left; exact (eq_sym H').
      * contradiction.
    + destruct H as [H' | Hin].
      * subst x. simpl. auto.
      * contradiction.
  - destruct (i <=? a) eqn:Hcmp; simpl.
    + split; intro H.
      * destruct H as [Hx | Htail].
        -- left; exact (eq_sym Hx).
        -- right; exact Htail.
      * destruct H as [Hx | Hin].
        -- subst x. simpl. auto.
        -- right; exact Hin.
    + split; intro H.
      * destruct H as [Hxa | HinIns].
        -- right. simpl. left. exact Hxa.
        -- (* use IH on the tail insert *)
           apply (proj1 IH) in HinIns.
           destruct HinIns as [Hix | Hinl].
           ++ left; exact Hix.
           ++ right. simpl. right. exact Hinl.
      * destruct H as [Hix | HinA].
        -- subst x.
           right.
           apply (proj2 IH).
           left; reflexivity.
        -- (* x is in a::l *)
           simpl in HinA.
           destruct HinA as [Hxa | Hinl].
           ++ left; exact Hxa.
           ++ right.
              apply (proj2 IH).
              right; exact Hinl.
Qed.


(* Extracted target lemma. *)
Lemma insert_preserves_lower_bound :
  forall a i l,
    (forall x, In x l -> a <= x) ->
    a <= i ->
    forall x, In x (insert i l) -> a <= x.
Proof.
  intros a i l Hall Hle x HIn.
  apply in_insert in HIn.
  destruct HIn as [HIn | HIn].
  - subst x.
    exact Hle.
  - apply Hall.
    exact HIn.
Qed.

End CoqLoad_ae9184e9abbb.
