(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: listEq_eq_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8593f2b8e2bb.
Require Import Setoid.

Require Import RelationClasses.

Require Import Morphisms.

Require Import List.

Set Implicit Arguments.

Fixpoint map' {T U : Type} (f : T -> U) (l : list T) : list U :=
  match l with
  | nil => nil
  | x :: xs => f x :: map' f xs
  end.

Arguments map' {T U} f l.

Inductive listEq {T} (eqT : relation T) : relation (list T) :=
| listEq_nil : listEq eqT nil nil
| listEq_cons :
    forall x x' y y',
      eqT x x' ->
      listEq eqT y y' ->
      listEq eqT (x :: y) (x' :: y').

Definition hd_opt {T} (l : list T) : option T :=
  match l with
  | nil => None
  | x :: _ => Some x
  end.

Notation hd := hd_opt (only parsing).

Definition food (F : bool -> bool -> bool) (x y z : bool) : bool := F x (F y z).

Arguments food F x y z.

Inductive optionEq {T} (eqT : relation T) : relation (option T) :=
| optionEq_None : optionEq eqT None None
| optionEq_Some : forall x y, eqT x y -> optionEq eqT (Some x) (Some y).

Arguments optionEq {T} eqT _ _.

Lemma listEq_refl :
  forall T (eqT : relation T),
    Reflexive eqT ->
    Reflexive (listEq eqT).
Proof.
intros T eqT Hrefl l.
induction l as [|x xs IH].
- constructor.
- constructor.
  + apply Hrefl.
  + apply IH.
Qed.

Lemma listEq_eq :
  forall T (l l' : list T),
    listEq (@eq T) l l' ->
    l = l'.
Proof.
intros T l l' Hrel.
induction Hrel.
- reflexivity.
- simpl. f_equal; assumption.
Qed.


(* Extracted target lemma. *)
Lemma listEq_eq_iff :
  forall T (l l' : list T),
    listEq (@eq T) l l' <-> l = l'.
Proof.
intros T l l'.
split.
- apply listEq_eq.
- intro H. subst. apply listEq_refl. intro x. reflexivity.
Qed.

End CoqLoad_8593f2b8e2bb.
