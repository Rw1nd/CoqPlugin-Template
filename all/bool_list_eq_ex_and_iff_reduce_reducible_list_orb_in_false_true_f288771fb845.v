(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_52_theories_Structures_Reducible.v
   Target lemma: reduce_list_existsb_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f288771fb845.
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

Lemma reduce_list_existsb :
    forall (p : E -> bool) (l : list E),
      reduce false p orb l = existsb p l.
  Proof.
    intros p l.
    induction l as [|x xs IH].
    - reflexivity.
    - destruct xs as [|y ys].
      + (* l = [x] *)
        rewrite (reduce_list_singleton bool false p orb x).
        cbn [existsb].
        rewrite orb_false_r.
        reflexivity.
      + (* l = x :: y :: ys *)
        rewrite (reduce_list_cons_cons bool false p orb x y ys).
        cbn [existsb].
        rewrite IH.
        reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma reduce_list_existsb_true_iff :
    forall (p : E -> bool) (l : list E),
      reduce false p orb l = true <-> exists x, In x l /\ p x = true.
  Proof.
    intros p l.
    rewrite reduce_list_existsb.
    induction l as [|x xs IH]; cbn.
    - split.
      + intros H. discriminate H.
      + intros [y [Hy _]]. contradiction.
    - destruct IH as [IH1 IH2].
      rewrite orb_true_iff.
      split.
      + intros [Hx | Hxs].
        * exists x. split.
          { left. reflexivity. }
          exact Hx.
        * destruct (IH1 Hxs) as [y [Hy1 Hy2]].
          exists y. split.
          { right. exact Hy1. }
          exact Hy2.
      + intros [y [[Hy | Hy] Hyb]].
        * subst y. left. exact Hyb.
        * right. apply IH2. exists y. split; assumption.
  Qed.

End ListReduceLemmas.
End CoqLoad_f288771fb845.
