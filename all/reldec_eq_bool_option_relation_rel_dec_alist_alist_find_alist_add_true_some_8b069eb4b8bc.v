(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_70_theories_Data_Map_FMapAList.v
   Target lemma: alist_find_add_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8b069eb4b8bc.
Require Import Coq.Classes.RelationClasses.

Require Import Coq.Lists.List.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Structures.Functor.

From Coq Require Import
     Basics.

From ExtLib Require Import
     Extras
     OptionMonad.

Import
  FunNotation
  FunctorNotation.

Import MonadNotation.

Section AListFacts.

Context {K : Type}.

Context {R : Coq.Relations.Relation_Definitions.relation K}.

Context {RD_K : RelDec R}.

Context {V : Type}.

Definition alist : Type := list (K * V).

Fixpoint alist_find (k : K) (m : alist) : option V :=
    match m with
    | nil => None
    | (k', v) :: ms => if k ?[ R ] k' then Some v else alist_find k ms
    end.

Definition mapsto_alist (m : alist) (k : K) (v : V) : Prop :=
    alist_find k m = Some v.

Definition alist_find' (k : K) : alist -> option V :=
    fun m =>
      match find (fun x => rel_dec k (fst x)) m with
      | Some x => Some (snd x)
      | None => None
      end.

Definition alist_remove (k : K) (m : alist) : alist :=
    List.filter (fun x => negb (k ?[ R ] fst x)) m.

Definition alist_add (k : K) (v : V) (m : alist) : alist :=
    (k, v) :: alist_remove k m.

Section FoldDefs.

Context {T : Type}.

Variable f : K -> V -> T -> T.

Definition fold_alist' : T -> alist -> T :=
      fun acc m => fold_left (fun acc kv => uncurry f kv acc) m acc.

Fixpoint fold_alist (acc : T) (map : alist) : T :=
      match map with
      | nil => acc
      | (k, v) :: m =>
        let acc := f k v acc in
        fold_alist acc m
      end.

End FoldDefs.

Arguments fold_alist' {T} f acc map.

Arguments fold_alist {T} f acc map.

Definition alist_union (m1 m2 : alist) : alist :=
    fold_alist alist_add m2 m1.

Fixpoint alist_unique (m : alist) : Prop :=
    match m with
    | nil => True
    | (k, _) :: ms => alist_find k ms = None /\ alist_unique ms
    end.

Definition alist_equiv (m1 m2 : alist) : Prop :=
    forall k, alist_find k m1 = alist_find k m2.

Section RelationLaws.

Hypothesis R_refl : forall x : K, x ?[ R ] x = true.

Hypothesis R_sym : forall x y : K, x ?[ R ] y = true -> y ?[ R ] x = true.

Hypothesis R_trans : forall x y z : K,
        x ?[ R ] y = true -> y ?[ R ] z = true -> x ?[ R ] z = true.

Lemma alist_find_add_hit :
      forall k k' v m,
        k ?[ R ] k' = true ->
        alist_find k (alist_add k' v m) = Some v.
    Proof.
      intros k k' v m H.
      unfold alist_add.
      simpl.
      rewrite H.
      reflexivity.
    Qed.


(* Extracted target lemma. *)
Lemma alist_find_add_eq :
      forall k v m,
        alist_find k (alist_add k v m) = Some v.
    Proof.
      intros k v m.
      apply alist_find_add_hit.
      apply R_refl.
    Qed.

End RelationLaws.
End AListFacts.
End CoqLoad_8b069eb4b8bc.
