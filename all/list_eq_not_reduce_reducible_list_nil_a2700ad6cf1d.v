(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_52_theories_Structures_Reducible.v
   Target lemma: reduce_list_nonempty_base_irrelevant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a2700ad6cf1d.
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


(* Extracted target lemma. *)
Lemma reduce_list_nonempty_base_irrelevant :
    forall (A : Type) (l : list E) (base1 base2 : A)
      (single : E -> A) (join : A -> A -> A),
      l <> [] ->
      reduce base1 single join l = reduce base2 single join l.
  Proof.
    intros A l.
    induction l as [|x xs IH]; intros base1 base2 single join Hneq.
    - contradiction.
    - destruct xs as [|y ys].
      + reflexivity.
      + assert (Htail :
                  reduce base1 single join (y :: ys) =
                  reduce base2 single join (y :: ys)) by
          (apply IH; discriminate).
        cbn.
        cbn in Htail.
        rewrite Htail.
        reflexivity.
  Qed.

End ListReduceLemmas.
End CoqLoad_a2700ad6cf1d.
