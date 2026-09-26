(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: listEq_In
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9e3e3c8ee994.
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


(* Extracted target lemma. *)
Lemma listEq_In :
  forall T (eqT : relation T) x l l',
    listEq eqT l l' ->
    In x l ->
    exists x', In x' l' /\ eqT x x'.
Proof.
intros T eqT x l l' Hrel.
induction Hrel as [|a b xs ys Hab Hrel IH]; simpl; intros Hin.
- contradiction.
- destruct Hin as [Hin | Hin].
  + subst. exists b. split.
    * left. reflexivity.
    * exact Hab.
  + apply IH in Hin.
    destruct Hin as [z [Hz1 Hz2]].
    exists z. split.
    * right. exact Hz1.
    * exact Hz2.
Qed.

End CoqLoad_9e3e3c8ee994.
