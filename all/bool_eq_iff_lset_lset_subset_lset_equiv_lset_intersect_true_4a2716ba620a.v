(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: lset_intersect_absorb
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a2716ba620a.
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

Lemma allb_true_iff_lset :
  forall (f : T -> bool) (ls : lset T),
    allb f ls = true <-> forall x : T, In x ls -> f x = true.
Proof.
  intros f ls.
  induction ls as [|a ls IH]; simpl.
  - split.
    + intros _ x H.
      contradiction.
    + intros _.
      reflexivity.
  - split.
    + intros Hall x Hin.
      simpl in Hall.
      destruct Hin as [Hax | Hinx].
      * subst x.
        apply Bool.andb_true_iff in Hall as [Ha _].
        exact Ha.
      * apply Bool.andb_true_iff in Hall as [_ Htail].
        pose proof (proj1 IH Htail) as Hforall.
        exact (Hforall x Hinx).
    + intros H.
      apply Bool.andb_true_iff.
      split.
      * apply H.
        left; reflexivity.
      * apply (proj2 IH).
        intros x Hinx.
        apply H.
        right; exact Hinx.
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

Lemma lset_subset_spec :
  forall l r : lset T, lset_subset l r = true <-> lset_incl l r.
Proof.
  intros l r.
  unfold lset_subset, lset_incl.
  split.
  - intro H.
    pose proof (proj1 (allb_true_iff_lset (fun x => lset_contains x r) l) H) as Hforall.
    intros x Hx.
    apply lset_contains_complete.
    apply Hforall.
    exact Hx.
  - intro H.
    apply (proj2 (allb_true_iff_lset (fun x => lset_contains x r) l)).
    intros x Hx.
    apply lset_contains_sound.
    apply H.
    exact Hx.
Qed.


(* Extracted target lemma. *)
Lemma lset_intersect_absorb :
  forall l r : lset T,
    lset_subset l r = true ->
    lset_equiv (lset_intersect l r) l.
Proof.
  intros l r Hsub x.
  apply (proj1 (lset_subset_spec l r)) in Hsub.
  split.
  - intro H.
    apply (proj1 (lset_intersect_spec x l r)) in H.
    tauto.
  - intro H.
    apply (proj2 (lset_intersect_spec x l r)).
    split.
    + exact H.
    + apply Hsub.
      exact H.
Qed.

End LSetFacts.
End CoqLoad_4a2716ba620a.
