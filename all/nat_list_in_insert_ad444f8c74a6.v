(* Source: extracted_lemmas-gpt/VFA/VFA_3_Decide.v
   Target lemma: insert_in_old
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad444f8c74a6.
From VFA Require Import Perm.

Require Import Coq.Lists.List Coq.Lists.ListDec Coq.Arith.PeanoNat Coq.Bool.Bool Coq.Sorting.Permutation Coq.micromega.Lia.

Import ListNotations.

Lemma less37 : 3 < 7.
Proof. lia. Qed.

Lemma greater23 : 3 > 2.
Proof. lia. Qed.

Definition lt_dec (a b : nat) : {a < b} + {~ a < b}.
Proof.
  destruct (a <? b) eqn:H.
  - left. apply Nat.ltb_lt. exact H.
  - right. intro Hab. apply Nat.ltb_lt in Hab. rewrite H in Hab. discriminate.
Defined.

Definition lt_dec' (a b : nat) : {a < b} + {~ a < b} := lt_dec a b.

Definition le_dec (a b : nat) : {a <= b} + {~ a <= b}.
Proof.
  destruct (a <=? b) eqn:H.
  - left. apply Nat.leb_le. exact H.
  - right. intro Hab. apply Nat.leb_le in Hab. rewrite H in Hab. discriminate.
Defined.

Definition t1 := sumbool (3 < 7) (3 > 2).

Definition t2 := sumbool (3 < 7) (2 > 3).

Definition t4 := forall a b, {a < b} + {~ a < b}.

Definition v1a : t1 := left less37.

Definition v1b : t1 := right greater23.

Definition v2a : t2 := left less37.

Definition v3 : {3 < 7} + {~ 3 < 7} := left less37.

Definition is_3_less_7 : bool :=
  match v3 with
  | left _ => true
  | right _ => false
  end.

Definition lt_dec_axiom_2 : t4 := lt_dec.

Definition max_with_axiom (i j : nat) : nat :=
  if lt_dec_axiom_2 i j then j else i.

Definition list_nat_eq_dec :
  forall al bl : list nat, {al = bl} + {al <> bl}.
Proof.
  apply list_eq_dec.
  apply Nat.eq_dec.
Defined.

Definition list_nat_in :
  forall (i : nat) (al : list nat), {In i al} + {~ In i al}.
Proof.
  intros i al.
  apply In_dec.
  apply Nat.eq_dec.
Defined.

Inductive sorted : list nat -> Prop :=
  | sorted_nil : sorted nil
  | sorted_1 : forall x, sorted (x :: nil)
  | sorted_cons :
      forall x y l, x <= y -> sorted (y :: l) -> sorted (x :: y :: l).

Fixpoint insert (x : nat) (l : list nat) : list nat :=
  match l with
  | nil => x :: nil
  | h :: t => if le_dec x h then x :: h :: t else h :: insert x t
  end.

Fixpoint sort (l : list nat) : list nat :=
  match l with
  | nil => nil
  | h :: t => insert h (sort t)
  end.

Lemma In_cons_iff_nat :
  forall x h (t : list nat), In x (h :: t) <-> x = h \/ In x t.
Proof.
  intros x h t.
  simpl.
  split; intro H.
  - destruct H as [Heq | Hin].
    + left; symmetry; exact Heq.
    + right; exact Hin.
  - destruct H as [Heq | Hin].
    + left; symmetry; exact Heq.
    + right; exact Hin.
Qed.

Lemma In_insert_iff :
  forall x y l, In y (insert x l) <-> y = x \/ In y l.
Proof.
  intros x y l.
  induction l as [|a l IH].
  - simpl.
    exact (In_cons_iff_nat y x []).
  - simpl.
    destruct (le_dec x a) as [Hle | Hnle].
    + simpl.
      exact (In_cons_iff_nat y x (a :: l)).
    + simpl.
      split; intro H.
      * apply (proj1 (In_cons_iff_nat y a (insert x l))) in H.
        destruct H as [Hya | Hyins].
        -- right.
           apply (proj2 (In_cons_iff_nat y a l)).
           left; exact Hya.
        -- apply (proj1 IH) in Hyins.
           destruct Hyins as [Hyx | Hyinl].
           ++ left; exact Hyx.
           ++ right.
              apply (proj2 (In_cons_iff_nat y a l)).
              right; exact Hyinl.
      * destruct H as [Hyx | Hyin_a].
        -- apply (proj2 (In_cons_iff_nat y a (insert x l))).
           right.
           apply (proj2 IH).
           left; exact Hyx.
        -- apply (proj2 (In_cons_iff_nat y a (insert x l))).
           apply (proj1 (In_cons_iff_nat y a l)) in Hyin_a.
           destruct Hyin_a as [Hya | Hyinl].
           ++ left; exact Hya.
           ++ right.
              apply (proj2 IH).
              right; exact Hyinl.
Qed.


(* Extracted target lemma. *)
Lemma insert_in_old :
  forall x y l, In y l -> In y (insert x l).
Proof.
  intros x y l Hin.
  rewrite (In_insert_iff x y l).
  auto.
Qed.

End CoqLoad_ad444f8c74a6.
