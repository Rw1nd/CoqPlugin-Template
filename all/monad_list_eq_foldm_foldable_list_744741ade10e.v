(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_52_theories_Structures_Reducible.v
   Target lemma: foldM_list_extensionality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_744741ade10e.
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
Lemma foldM_list_extensionality :
      forall (A : Type) (add1 add2 : E -> A -> m A) (l : list E)
        (base1 base2 : m A),
        base1 = base2 ->
        (forall x acc, add1 x acc = add2 x acc) ->
        foldM add1 base1 l = foldM add2 base2 l.
    Proof.
      intros A add1 add2 l.
      induction l as [|x xs IH]; intros base1 base2 Hbase Hadd; cbn.
      - exact Hbase.
      - subst base2.
        assert (Hx : add1 x = add2 x).
        { extensionality a. apply Hadd. }
        rewrite Hx.
        apply IH; [reflexivity | exact Hadd].
    Qed.

End WithElement.
End ListMonadicLemmas.
End CoqLoad_744741ade10e.
