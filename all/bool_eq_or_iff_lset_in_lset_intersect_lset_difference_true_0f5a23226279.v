(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: lset_intersect_difference_partition
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f5a23226279.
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


(* Extracted target lemma. *)
Lemma lset_intersect_difference_partition :
  forall l r : lset T, forall x : T,
    In x l -> In x (lset_intersect l r) \/ In x (lset_difference l r).
Proof.
  intros l r x Hin.
  destruct (lset_contains x r) eqn:Hc.
  - left.
    apply (proj2 (lset_intersect_spec x l r)).
    split.
    + exact Hin.
    + apply lset_contains_complete.
      exact Hc.
  - right.
    apply (proj2 (lset_difference_spec x l r)).
    split.
    + exact Hin.
    + apply (proj1 (lset_contains_false_iff x r)).
      exact Hc.
Qed.

End LSetFacts.
End CoqLoad_0f5a23226279.
