(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: lset_add_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_11a45bc982f1.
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

Lemma lset_add_intro : forall v : T, forall ls : lset T, In v (lset_add v ls).
Proof.
  intros v ls.
  apply (proj2 (lset_add_spec v v ls)).
  left.
  reflexivity.
Qed.

Lemma lset_contains_add_eq : forall v : T, forall ls : lset T, lset_contains v (lset_add v ls) = true.
Proof.
  intros v ls.
  apply lset_contains_sound.
  apply lset_add_intro.
Qed.


(* Extracted target lemma. *)
Lemma lset_add_idempotent : forall v : T, forall ls : lset T, lset_add v (lset_add v ls) = lset_add v ls.
Proof.
  intros v ls.
  unfold lset_add at 1.
  rewrite lset_contains_add_eq.
  reflexivity.
Qed.

End LSetFacts.
End CoqLoad_11a45bc982f1.
