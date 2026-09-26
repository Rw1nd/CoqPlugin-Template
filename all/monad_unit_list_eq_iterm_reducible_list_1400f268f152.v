(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_52_theories_Structures_Reducible.v
   Target lemma: iterM_list_extensionality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1400f268f152.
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

End ListReduceLemmas.

Section ListMonadicLemmas.

Context {m : Type -> Type}.

Context `{Monad m}.

Hypothesis bind_ret_l :
    forall (A B : Type) (a : A) (k : A -> m B),
      bind (ret a) k = k a.

Hypothesis bind_ret_r :
    forall (A : Type) (ma : m A),
      bind ma (fun a => ret a) = ma.

Hypothesis bind_assoc :
    forall (A B C : Type) (ma : m A) (k : A -> m B) (h : B -> m C),
      bind (bind ma k) h = bind ma (fun a => bind (k a) h).

Section WithElement.

Context {E : Type}.


(* Extracted target lemma. *)
Lemma iterM_list_extensionality :
      forall (f g : E -> m unit) (l : list E),
        (forall x, f x = g x) ->
        iterM f l = iterM g l.
    Proof.
      intros f g l Hfg.
      induction l as [|x xs IH]; cbn.
      - reflexivity.
      - destruct xs as [|y ys].
        + apply Hfg.
        + rewrite (Hfg x).
          apply f_equal.
          extensionality u.
          destruct u.
          exact IH.
    Qed.

End WithElement.
End ListMonadicLemmas.
End CoqLoad_1400f268f152.
