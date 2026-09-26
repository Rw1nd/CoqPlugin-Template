(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: optionEq_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bdcdfcd7aa8b.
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
Lemma optionEq_trans :
  forall T (eqT : relation T),
    Transitive eqT ->
    Transitive (optionEq eqT).
Proof.
intros T eqT Htrans o1 o2 o3 H12 H23.
destruct H12.
- inversion H23. constructor.
- inversion H23; subst. constructor. eapply Htrans; eauto.
Qed.

End CoqLoad_bdcdfcd7aa8b.
