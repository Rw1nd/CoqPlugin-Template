(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_52_theories_Structures_Reducible.v
   Target lemma: reduce_list_forallb_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7e1df9011d2c.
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

Lemma reduce_list_singleton :
    forall (A : Type) (base : A) (single : E -> A) (join : A -> A -> A) (x : E),
      reduce base single join (x :: nil) = single x.
  Proof.
    reflexivity.
  Qed.

Lemma reduce_list_cons_cons :
    forall (A : Type) (base : A) (single : E -> A) (join : A -> A -> A)
      (x y : E) (xs : list E),
      reduce base single join (x :: y :: xs) =
      join (single x) (reduce base single join (y :: xs)).
  Proof.
    reflexivity.
  Qed.

Lemma reduce_list_forallb :
    forall (p : E -> bool) (l : list E),
      reduce true p andb l = forallb p l.
  Proof.
    intros p l.
    induction l as [|x xs IH].
    - reflexivity.
    - destruct xs as [|y ys].
      + rewrite (reduce_list_singleton bool true p andb x).
        cbn [forallb].
        rewrite andb_true_r.
        reflexivity.
      + rewrite (reduce_list_cons_cons bool true p andb x y ys).
        cbn [forallb].
        rewrite IH.
        reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma reduce_list_forallb_true_iff :
    forall (p : E -> bool) (l : list E),
      reduce true p andb l = true <-> forall x, In x l -> p x = true.
  Proof.
    intros p l.
    rewrite reduce_list_forallb.
    induction l as [|x xs IH]; cbn.
    - split.
      + intros _. intros y Hy. contradiction.
      + intros _. reflexivity.
    - destruct IH as [IH1 IH2].
      rewrite andb_true_iff.
      split.
      + intros [Hx Hxs] y [Hy | Hy].
        * subst y. exact Hx.
        * apply (IH1 Hxs y Hy).
      + intros Hall.
        split.
        * apply Hall. left. reflexivity.
        * apply IH2. intros y Hy. apply Hall. right. exact Hy.
  Qed.

End ListReduceLemmas.
End CoqLoad_7e1df9011d2c.
