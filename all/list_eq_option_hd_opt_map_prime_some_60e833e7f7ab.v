(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: hd_map'_Some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60e833e7f7ab.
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

Lemma hd_map' :
  forall T U (f : T -> U) (l : list T),
    hd (map' f l) = option_map f (hd l).
Proof.
intros T U f l.
destruct l as [|x xs]; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma hd_map'_Some :
  forall T U (f : T -> U) (l : list T) x,
    hd l = Some x ->
    hd (map' f l) = Some (f x).
Proof.
intros T U f l x H.
rewrite hd_map'.
rewrite H.
reflexivity.
Qed.

End CoqLoad_60e833e7f7ab.
