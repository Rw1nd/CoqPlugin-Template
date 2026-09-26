(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_52_theories_Structures_Reducible.v
   Target lemma: reduce_list_homomorphism
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c40e1131bdd0.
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

End GenericLemmas.

Fixpoint list_fold {E A : Type} (add : E -> A -> A) (base : A) (t : list E) : A :=
  match t with
  | [] => base
  | x :: xs => list_fold add (add x base) xs
  end.

Fixpoint list_reduce {E A : Type} (base : A) (single : E -> A)
  (join : A -> A -> A) (t : list E) : A :=
  match t with
  | [] => base
  | x :: [] => single x
  | x :: xs => join (single x) (list_reduce base single join xs)
  end.

Instance Foldable_list (E : Type) : Foldable (list E) E := {
  fold := @list_fold E
}.

Instance Reducible_list (E : Type) : Reducible (list E) E := {
  reduce := @list_reduce E
}.

Section ListFoldLemmas.

Context {E : Type}.

End ListFoldLemmas.

Section ListReduceLemmas.

Context {E : Type}.

Lemma reduce_list_cons_cons :
    forall (A : Type) (base : A) (single : E -> A) (join : A -> A -> A)
      (x y : E) (xs : list E),
      reduce base single join (x :: y :: xs) =
      join (single x) (reduce base single join (y :: xs)).
  Proof.
    reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma reduce_list_homomorphism :
    forall (A B : Type) (h : A -> B) (base : A) (single : E -> A)
      (join : A -> A -> A) (join' : B -> B -> B) (l : list E),
      (forall x y, h (join x y) = join' (h x) (h y)) ->
      h (reduce base single join l) =
      reduce (h base) (fun e => h (single e)) join' l.
  Proof.
    intros A B h base single join join' l Hjoin.
    induction l as [|x xs IH].
    - reflexivity.
    - destruct xs as [|y ys].
      + reflexivity.
      + (* l = x :: y :: ys *)
        rewrite (reduce_list_cons_cons A base single join x y ys).
        rewrite (Hjoin (single x) (reduce base single join (y :: ys))).
        rewrite (reduce_list_cons_cons B (h base) (fun e => h (single e)) join' x y ys).
        rewrite IH.
        reflexivity.
  Qed.

End ListReduceLemmas.
End CoqLoad_c40e1131bdd0.
