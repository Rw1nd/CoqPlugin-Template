(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_52_theories_Structures_Reducible.v
   Target lemma: reduceM_congr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_89b7977d60bc.
Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Structures.BinOps.

Require Import ExtLib.Structures.Monad.

Require Import Coq.Lists.List.

Require Import Coq.Bool.Bool.

Require Import Coq.Logic.FunctionalExtensionality.

Require Import Coq.micromega.Lia.

Import ListNotations.

Class Foldable (T E : Type) : Type := {
  fold : forall {A}, (E -> A -> A) -> A -> T -> A
}.

Class Reducible (T E : Type) : Type := {
  reduce : forall {A}, A -> (E -> A) -> (A -> A -> A) -> T -> A
}.

Definition iterM {T E : Type} `{Reducible T E} {m : Type -> Type} `{Monad m}
  (f : E -> m unit) (t : T) : m unit :=
  reduce (ret tt) f (fun x y => bind x (fun _ => y)) t.

Definition reduceM {T E : Type} `{Reducible T E} {m : Type -> Type} `{Monad m}
  {A : Type} (base : m A) (single : E -> m A)
  (join : A -> A -> m A) (t : T) : m A :=
  reduce base single
    (fun x y => bind x (fun x0 => bind y (fun y0 => join x0 y0))) t.

Definition foldM {T E : Type} `{Foldable T E} {m : Type -> Type} `{Monad m}
  {A : Type} (add : E -> A -> m A) (base : m A) (t : T) : m A :=
  fold (fun x acc => bind acc (add x)) base t.

Section GenericLemmas.

Context {T E : Type}.

Context `{Foldable T E}.

Context `{Reducible T E}.

Context {m : Type -> Type}.

Context `{Monad m}.


(* Extracted target lemma. *)
Lemma reduceM_congr :
    forall (A : Type) (base1 base2 : m A)
      (single1 single2 : E -> m A) (join1 join2 : A -> A -> m A)
      (t1 t2 : T),
      base1 = base2 ->
      single1 = single2 ->
      join1 = join2 ->
      t1 = t2 ->
      reduceM base1 single1 join1 t1 = reduceM base2 single2 join2 t2.
  Proof.
    intros A base1 base2 single1 single2 join1 join2 t1 t2
      Hbase Hsingle Hjoin Ht.
    subst.
    reflexivity.
  Qed.

End GenericLemmas.
End CoqLoad_89b7977d60bc.
