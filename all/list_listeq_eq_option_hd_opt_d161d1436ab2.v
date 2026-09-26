(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: hd_listEq_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d161d1436ab2.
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

Lemma optionEq_eq :
  forall T (o o' : option T),
    optionEq (@eq T) o o' ->
    o = o'.
Proof.
intros T o o' H.
inversion H; subst; reflexivity.
Qed.

Lemma listEq_hd :
  forall T (eqT : relation T) l l',
    listEq eqT l l' ->
    optionEq eqT (hd l) (hd l').
Proof.
intros T eqT l l' Hrel.
induction Hrel; simpl.
- constructor.
- constructor. assumption.
Qed.


(* Extracted target lemma. *)
Lemma hd_listEq_eq :
  forall T (l l' : list T),
    listEq (@eq T) l l' ->
    hd l = hd l'.
Proof.
intros T l l' Hrel.
apply optionEq_eq.
apply listEq_hd.
assumption.
Qed.

End CoqLoad_d161d1436ab2.
