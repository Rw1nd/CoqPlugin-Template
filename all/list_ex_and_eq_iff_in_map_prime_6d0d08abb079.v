(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_18_theories_Tactics_Parametric.v
   Target lemma: In_map'_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6d0d08abb079.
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
Lemma In_map'_iff :
  forall T U (f : T -> U) (l : list T) (y : U),
    In y (map' f l) <-> exists x, In x l /\ y = f x.
Proof.
intros T U f l.
induction l as [|a l IH]; intros y; simpl.
- split.
  + intros H. contradiction.
  + intros [x [H _]]. contradiction.
- split.
  + intros H.
    destruct H as [H | H].
    * exists a. split.
      -- left. reflexivity.
      -- symmetry. exact H.
    * apply IH in H.
      destruct H as [x [Hx Hy]].
      exists x. split.
      -- right. exact Hx.
      -- exact Hy.
  + intros [x [[Hx | Hx] Hy]].
    * subst. left. reflexivity.
    * right. apply IH. exists x. split; assumption.
Qed.

End CoqLoad_6d0d08abb079.
