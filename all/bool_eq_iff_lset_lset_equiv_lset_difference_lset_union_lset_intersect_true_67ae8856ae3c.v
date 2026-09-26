(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: lset_difference_union_distr_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67ae8856ae3c.
Require Import List.

Require Import ExtLib.Structures.Sets.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Data.List.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Structures.Functor.

Import ListNotations.

Definition lset (T : Type) : Type := list T.

Section LSetFacts.

Variable T : Type.

Variable R_dec : T -> T -> bool.

Hypothesis R_dec_correct : forall x y : T, R_dec x y = true <-> x = y.

Fixpoint lset_contains (v : T) (ls : lset T) : bool :=
  match ls with
  | nil => false
  | l :: ls => if R_dec v l then true else lset_contains v ls
  end.

Definition lset_difference (l r : lset T) : lset T :=
  List.filter (fun x => negb (lset_contains x r)) l.

Definition lset_intersect (l r : lset T) : lset T :=
  List.filter (fun x => lset_contains x r) l.

Definition lset_subset (l r : lset T) : bool :=
  allb (fun x => lset_contains x r) l.

Definition lset_add (v : T) (ls : lset T) : lset T :=
  if lset_contains v ls then ls else v :: ls.

Definition lset_remove (v : T) : lset T -> lset T :=
  List.filter (fun x => negb (R_dec v x)).

Definition lset_union (l r : lset T) : lset T :=
  fold_left (fun x y => lset_add y x) l r.

Definition lset_empty : lset T := nil.

Definition lset_incl (l r : lset T) : Prop :=
  forall x : T, In x l -> In x r.

Definition lset_equiv (l r : lset T) : Prop :=
  forall x : T, In x l <-> In x r.

Definition lset_disjoint (l r : lset T) : Prop :=
  forall x : T, ~ (In x l /\ In x r).

Lemma R_dec_refl : forall x : T, R_dec x x = true.
Proof.
  intro x.
  apply R_dec_correct.
  reflexivity.
Qed.

Lemma lset_contains_complete : forall x : T, forall ls : lset T, lset_contains x ls = true -> In x ls.
Proof.
  intros x ls.
  induction ls as [|a ls IH]; simpl.
  - discriminate.
  - intros H.
    destruct (R_dec x a) eqn:Hxa.
    + left.
      symmetry.
      apply (proj1 (R_dec_correct x a)).
      exact Hxa.
    + right.
      apply IH.
      exact H.
Qed.

Lemma lset_contains_sound : forall x : T, forall ls : lset T, In x ls -> lset_contains x ls = true.
Proof.
  intros x ls.
  induction ls as [|a ls IH]; simpl.
  - contradiction.
  - intros H.
    destruct H as [H | H].
    + subst a.
      rewrite R_dec_refl.
      reflexivity.
    + destruct (R_dec x a) eqn:Hxa.
      * reflexivity.
      * apply IH.
        exact H.
Qed.

Lemma lset_contains_false_iff : forall x : T, forall ls : lset T, lset_contains x ls = false <-> ~ In x ls.
Proof.
  intros x ls.
  split.
  - intro Hc.
    intro Hin.
    apply lset_contains_sound in Hin.
    rewrite Hin in Hc.
    discriminate.
  - intro Hnot.
    destruct (lset_contains x ls) eqn:Hc.
    + exfalso.
      apply Hnot.
      apply lset_contains_complete.
      exact Hc.
    + reflexivity.
Qed.

Lemma lset_add_spec :
  forall x v : T, forall ls : lset T, In x (lset_add v ls) <-> x = v \/ In x ls.
Proof.
  intros x v ls.
  unfold lset_add.
  destruct (lset_contains v ls) eqn:Hc.
  - split.
    + intro H.
      right.
      exact H.
    + intro H.
      destruct H as [H | H].
      * subst x.
        apply lset_contains_complete in Hc.
        exact Hc.
      * exact H.
  - simpl.
    split.
    + intro H.
      destruct H as [H | H].
      * left.
        symmetry.
        exact H.
      * right.
        exact H.
    + intro H.
      destruct H as [H | H].
      * left.
        symmetry.
        exact H.
      * right.
        exact H.
Qed.

Lemma lset_add_spec_cons :
  forall x v : T, forall ls : lset T, In x (lset_add v ls) <-> In x ls \/ v = x.
Proof.
  intros x v ls.
  split.
  - intro H.
    apply (proj1 (lset_add_spec x v ls)) in H.
    destruct H as [H | H].
    + right.
      symmetry.
      exact H.
    + left.
      exact H.
  - intro H.
    apply (proj2 (lset_add_spec x v ls)).
    destruct H as [H | H].
    + right.
      exact H.
    + left.
      symmetry.
      exact H.
Qed.

Lemma lset_intersect_spec :
  forall x : T, forall l r : lset T, In x (lset_intersect l r) <-> In x l /\ In x r.
Proof.
  intros x l r.
  unfold lset_intersect.
  split.
  - intro H.
    apply filter_In in H.
    destruct H as [Hin Hc].
    split.
    + exact Hin.
    + apply lset_contains_complete.
      exact Hc.
  - intro H.
    destruct H as [Hinl Hinr].
    apply filter_In.
    split.
    + exact Hinl.
    + apply lset_contains_sound.
      exact Hinr.
Qed.

Lemma lset_difference_spec :
  forall x : T, forall l r : lset T, In x (lset_difference l r) <-> In x l /\ ~ In x r.
Proof.
  intros x l r.
  unfold lset_difference.
  split.
  - intro H.
    apply filter_In in H.
    destruct H as [Hin Hkeep].
    destruct (lset_contains x r) eqn:Hc.
    + simpl in Hkeep.
      discriminate.
    + split.
      * exact Hin.
      * apply (proj1 (lset_contains_false_iff x r)).
        exact Hc.
  - intro H.
    destruct H as [Hin Hnot].
    apply filter_In.
    split.
    + exact Hin.
    + destruct (lset_contains x r) eqn:Hc.
      * exfalso.
        apply Hnot.
        apply lset_contains_complete.
        exact Hc.
      * reflexivity.
Qed.

Lemma lset_union_acc_spec :
  forall ls acc : lset T, forall x : T,
    In x (fold_left (fun x y => lset_add y x) ls acc) <-> In x acc \/ In x ls.
Proof.
  intros ls.
  induction ls as [|a ls IH]; intros acc x; simpl.
  - tauto.
  - split.
    + intro H.
      apply IH in H.
      destruct H as [H | H].
      * apply (proj1 (lset_add_spec_cons x a acc)) in H.
        simpl.
        tauto.
      * simpl.
        tauto.
    + intro H.
      simpl in H.
      apply IH.
      destruct H as [Hacc | [Ha | Hls]].
      * left.
        apply (proj2 (lset_add_spec_cons x a acc)).
        left.
        exact Hacc.
      * left.
        apply (proj2 (lset_add_spec_cons x a acc)).
        right.
        exact Ha.
      * right.
        exact Hls.
Qed.

Lemma lset_union_spec :
  forall x : T, forall l r : lset T, In x (lset_union l r) <-> In x l \/ In x r.
Proof.
  intros x l r.
  unfold lset_union.
  split.
  - intro H.
    apply lset_union_acc_spec in H.
    tauto.
  - intro H.
    apply lset_union_acc_spec.
    tauto.
Qed.


(* Extracted target lemma. *)
Lemma lset_difference_union_distr_r :
  forall a b c : lset T,
    lset_equiv (lset_difference a (lset_union b c))
               (lset_intersect (lset_difference a b) (lset_difference a c)).
Proof.
  intros a b c x.
  split.
  - intro H.
    apply (proj1 (lset_difference_spec x a (lset_union b c))) in H.
    destruct H as [Ha Hnot].
    apply (proj2 (lset_intersect_spec x (lset_difference a b) (lset_difference a c))).
    split.
    + apply (proj2 (lset_difference_spec x a b)).
      split.
      * exact Ha.
      * intro Hb.
        apply Hnot.
        apply (proj2 (lset_union_spec x b c)).
        left.
        exact Hb.
    + apply (proj2 (lset_difference_spec x a c)).
      split.
      * exact Ha.
      * intro Hc.
        apply Hnot.
        apply (proj2 (lset_union_spec x b c)).
        right.
        exact Hc.
  - intro H.
    apply (proj1 (lset_intersect_spec x (lset_difference a b) (lset_difference a c))) in H.
    destruct H as [Hab Hac].
    apply (proj1 (lset_difference_spec x a b)) in Hab.
    apply (proj1 (lset_difference_spec x a c)) in Hac.
    destruct Hab as [Ha Hnotb].
    destruct Hac as [_ Hnotc].
    apply (proj2 (lset_difference_spec x a (lset_union b c))).
    split.
    + exact Ha.
    + intro Hubc.
      apply (proj1 (lset_union_spec x b c)) in Hubc.
      destruct Hubc as [Hb | Hc].
      * apply Hnotb.
        exact Hb.
      * apply Hnotc.
        exact Hc.
Qed.

End LSetFacts.
End CoqLoad_67ae8856ae3c.
