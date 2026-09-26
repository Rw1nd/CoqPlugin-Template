(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: listEq_Forall_transport
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_19827f50dfd2.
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
Lemma listEq_Forall_transport :
  forall T (eqT : relation T) (P Q : T -> Prop),
    (forall x y, eqT x y -> P x -> Q y) ->
    forall l l',
      listEq eqT l l' ->
      Forall P l ->
      Forall Q l'.
Proof.
intros T eqT P Q Himpl l l' Hrel Hfor.
revert Hfor.
induction Hrel as [|a b xs ys Hab Hrel IH]; intros Hfor.
- constructor.
- inversion Hfor; subst. constructor.
  + eapply Himpl; eauto.
  + apply IH. assumption.
Qed.

End CoqLoad_19827f50dfd2.
