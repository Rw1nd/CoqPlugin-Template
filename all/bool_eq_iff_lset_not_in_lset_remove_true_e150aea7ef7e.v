(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: lset_remove_absent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e150aea7ef7e.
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


(* Extracted target lemma. *)
Lemma lset_remove_absent : forall v : T, forall ls : lset T, ~ In v ls -> lset_remove v ls = ls.
Proof.
  intros v ls Hnot.
  induction ls as [|a ls IH]; simpl in *.
  - reflexivity.
  - destruct (R_dec v a) eqn:Hva.
    + exfalso.
      apply Hnot.
      left.
      symmetry.
      apply (proj1 (R_dec_correct v a)).
      exact Hva.
    + simpl.
      f_equal.
      apply IH.
      intro Hin.
      apply Hnot.
      right.
      exact Hin.
Qed.

End LSetFacts.
End CoqLoad_e150aea7ef7e.
