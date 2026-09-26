(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: lset_remove_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_491b1415628e.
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

Lemma lset_remove_spec :
  forall x v : T, forall ls : lset T, In x (lset_remove v ls) <-> In x ls /\ x <> v.
Proof.
  intros x v ls.
  unfold lset_remove.
  split.
  - intro H.
    apply filter_In in H.
    destruct H as [Hin Hkeep].
    destruct (R_dec v x) eqn:Hvx.
    + simpl in Hkeep.
      discriminate.
    + split.
      * exact Hin.
      * intro Heq.
        subst x.
        rewrite R_dec_refl in Hvx.
        discriminate.
  - intro H.
    destruct H as [Hin Hneq].
    apply filter_In.
    split.
    + exact Hin.
    + destruct (R_dec v x) eqn:Hvx.
      * exfalso.
        apply Hneq.
        symmetry.
        apply (proj1 (R_dec_correct v x)).
        exact Hvx.
      * reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma lset_remove_other :
  forall x v : T, forall ls : lset T, x <> v -> (In x (lset_remove v ls) <-> In x ls).
Proof.
  intros x v ls Hneq.
  split.
  - intro H.
    apply (proj1 (lset_remove_spec x v ls)) in H.
    tauto.
  - intro H.
    apply (proj2 (lset_remove_spec x v ls)).
    split; assumption.
Qed.

End LSetFacts.
End CoqLoad_491b1415628e.
