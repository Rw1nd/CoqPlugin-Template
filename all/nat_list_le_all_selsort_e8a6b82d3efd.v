(* Source: extracted_lemmas-gpt/VFA/VFA_1_Selection.v
   Target lemma: le_all_selsort
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e8a6b82d3efd.
From VFA Require Import Perm.

From Stdlib Require Export List.

From Stdlib Require Import Recdef.

From VFA Require Import Multiset.

From Stdlib Require Import Arith Lia PeanoNat.

Import ListNotations.

Inductive sorted : list nat -> Prop :=
  | sorted_nil : sorted []
  | sorted_1 : forall i, sorted [i]
  | sorted_cons :
      forall i j l, i <= j -> sorted (j :: l) -> sorted (i :: j :: l).

Fixpoint select (x : nat) (l : list nat) : nat * list nat :=
  match l with
  | [] => (x, [])
  | h :: t =>
      if x <=? h
      then let (j, l') := select x t in (j, h :: l')
      else let (j, l') := select h t in (j, x :: l')
  end.

Fixpoint selsort (l : list nat) (n : nat) : list nat :=
  match l, n with
  | _, O => []
  | [], _ => []
  | x :: r, S n' => let (y, r') := select x r in y :: selsort r' n'
  end.

Definition is_a_sorting_algorithm (f : list nat -> list nat) :=
  forall al, Permutation al (f al) /\ sorted (f al).

Definition le_all x xs := Forall (fun y => x <= y) xs.

Definition selection_sort (l : list nat) : list nat := selsort l (length l).

Lemma le_all_cons :
  forall x y xs, le_all x (y :: xs) -> x <= y /\ le_all x xs.
Proof.
  intros x y xs Hall.
  inversion Hall; subst.
  split; assumption.
Qed.

Lemma le_all_in :
  forall x xs y, le_all x xs -> In y xs -> x <= y.
Proof.
  intros x xs y Hall.
  induction Hall; simpl; intro Hin.
  - contradiction.
  - destruct Hin as [Hin | Hin].
    + subst. assumption.
    + apply IHHall. assumption.
Qed.

Lemma le_all_perm :
  forall x xs ys, Permutation xs ys -> le_all x xs -> le_all x ys.
Proof.
  intros x xs ys Hperm Hall.
  unfold le_all in *.
  apply Forall_forall.
  intros y Hy.
  apply le_all_in with (y := y) in Hall.
  - exact Hall.
  - eapply Permutation_in.
    + apply Permutation_sym. exact Hperm.
    + exact Hy.
Qed.

Lemma select_spec :
  forall x l,
    let (y, r) := select x l in
    Permutation (x :: l) (y :: r) /\
    le_all y r /\
    length r = length l /\
    y <= x /\
    le_all y l.
Proof.
  intros x l; revert x.
  induction l as [| h t IH]; intro x; simpl.
  - split.
    + apply Permutation_refl.
    + split.
      * constructor.
      * split.
        -- reflexivity.
        -- split.
           ++ lia.
           ++ constructor.
  - destruct (x <=? h) eqn:Hxh.
    + remember (select x t) as p eqn:Hp.
      destruct p as [j l'].
      simpl.
      specialize (IH x).
      rewrite <- Hp in IH.
      simpl in IH.
      destruct IH as [Hperm [Hallr [Hlen [Hjle Hallt]]]].
      split.
      * eapply Permutation_trans.
        -- apply perm_swap.
        -- eapply Permutation_trans.
           ++ apply perm_skip. exact Hperm.
           ++ apply perm_swap.
      * split.
        -- constructor.
           ++ apply Nat.leb_le in Hxh. lia.
           ++ exact Hallr.
        -- split.
           ++ simpl. now rewrite Hlen.
           ++ split.
              ** exact Hjle.
              ** constructor.
                 --- apply Nat.leb_le in Hxh. lia.
                 --- exact Hallt.
    + remember (select h t) as p eqn:Hp.
      destruct p as [j l'].
      simpl.
      specialize (IH h).
      rewrite <- Hp in IH.
      simpl in IH.
      destruct IH as [Hperm [Hallr [Hlen [Hjle Hallt]]]].
      split.
      * eapply Permutation_trans.
        -- apply perm_skip. exact Hperm.
        -- apply perm_swap.
      * split.
        -- constructor.
           ++ apply Nat.leb_gt in Hxh. lia.
           ++ exact Hallr.
        -- split.
           ++ simpl. now rewrite Hlen.
           ++ split.
              ** apply Nat.leb_gt in Hxh. lia.
              ** constructor; assumption.
Qed.

Lemma select_perm :
  forall x l,
    let (y, r) := select x l in Permutation (x :: l) (y :: r).
Proof.
  intros x l.
  destruct (select x l) as [y r] eqn:Hsel.
  simpl.
  pose proof (select_spec x l) as H.
  rewrite Hsel in H.
  simpl in H.
  destruct H as [Hperm [Hallr [Hlen [Hle Halll]]]].
  exact Hperm.
Qed.


(* Extracted target lemma. *)
Lemma le_all_selsort :
  forall x l n, le_all x l -> le_all x (selsort l n).
Proof.
  intros x l n; revert l.
  induction n as [| n IH]; intros l Hall; simpl.
  - destruct l; simpl; constructor.
  - destruct l as [| a r].
    + constructor.
    + remember (select a r) as p eqn:Hp.
      destruct p as [y r'].
      assert (Hall' : le_all x (y :: r')).
      {
        apply le_all_perm with (xs := a :: r).
        - pose proof (select_perm a r) as Hperm.
          rewrite <- Hp in Hperm.
          simpl in Hperm.
          exact Hperm.
        - exact Hall.
      }
      destruct (le_all_cons x y r' Hall') as [Hxy Hallr'].
      simpl.
      constructor.
      * exact Hxy.
      * apply IH. exact Hallr'.
Qed.

End CoqLoad_e8a6b82d3efd.
