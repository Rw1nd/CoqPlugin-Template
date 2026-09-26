(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: allb_true_iff_lset
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_421905a42d42.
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

End LSetFacts.
End CoqLoad_421905a42d42.
