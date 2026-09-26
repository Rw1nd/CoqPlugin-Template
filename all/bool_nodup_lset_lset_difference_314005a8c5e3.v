(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_8_theories_Data_Set_ListSet.v
   Target lemma: NoDup_lset_difference
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_314005a8c5e3.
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

Lemma NoDup_filter_lset :
  forall (p : T -> bool) (ls : lset T),
    NoDup ls -> NoDup (List.filter p ls).
Proof.
  intros p ls Hnd.
  induction ls as [|a ls IH]; simpl in *.
  - constructor.
  - inversion Hnd as [|a' ls' Hnotin Hnd']; subst.
    destruct (p a) eqn:Hpa.
    + constructor.
      * intro Hin.
        apply Hnotin.
        apply filter_In in Hin.
        tauto.
      * apply IH.
        exact Hnd'.
    + apply IH.
      exact Hnd'.
Qed.


(* Extracted target lemma. *)
Lemma NoDup_lset_difference : forall l r : lset T, NoDup l -> NoDup (lset_difference l r).
Proof.
  intros l r Hnd.
  unfold lset_difference.
  apply NoDup_filter_lset.
  exact Hnd.
Qed.

End LSetFacts.
End CoqLoad_314005a8c5e3.
