(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: optionEq_equivalence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d2d4f1d74c22.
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

Lemma optionEq_refl :
  forall T (eqT : relation T),
    Reflexive eqT ->
    Reflexive (optionEq eqT).
Proof.
intros T eqT Hrefl [x|].
- constructor. apply Hrefl.
- constructor.
Qed.

Lemma optionEq_sym :
  forall T (eqT : relation T),
    Symmetric eqT ->
    Symmetric (optionEq eqT).
Proof.
intros T eqT Hsym o o' H.
destruct H.
- constructor.
- constructor. apply Hsym. assumption.
Qed.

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


(* Extracted target lemma. *)
Theorem optionEq_equivalence :
  forall T (eqT : relation T),
    Equivalence eqT ->
    Equivalence (optionEq eqT).
Proof.
intros T eqT Heq.
destruct Heq as [Hrefl Hsym Htrans].
constructor.
- apply optionEq_refl. exact Hrefl.
- apply optionEq_sym. exact Hsym.
- apply optionEq_trans. exact Htrans.
Qed.

End CoqLoad_d2d4f1d74c22.
