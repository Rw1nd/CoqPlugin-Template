(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_4_theories_Data_List.v
   Target lemma: mapT_list_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3707b3aea465.
From Coq Require Import List EquivDec.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Reducible.

Require ExtLib.Data.Nat.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Structures.Traversable.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Applicative.

Export Coq.Lists.List.

From Coq Require Import Bool Lia Wf_nat.

Set Implicit Arguments.

Definition Monoid_list_app {T : Type} : Monoid (list T) :=
  {| monoid_plus := @app T; monoid_unit := @nil T |}.

Fixpoint allb {T : Type} (p : T -> bool) (ls : list T) : bool :=
  match ls with
  | nil => true
  | l :: ls => if p l then allb p ls else false
  end.

Inductive R_list_len {T : Type} : list T -> list T -> Prop :=
| R_l_len : forall n m, length n < length m -> R_list_len n m.

Fixpoint list_eqb {T : Type} {ED : RelDec (@eq T)} (ls rs : list T) : bool :=
  match ls, rs with
  | nil, nil => true
  | cons l ls, cons r rs => if rel_dec l r then list_eqb ls rs else false
  | _, _ => false
  end.

Fixpoint mapT_list
  {F : Type -> Type} {AF : Applicative F}
  {A B : Type} (f : A -> F B) (ls : list A) : F (list B) :=
  match ls with
  | nil => pure (@nil B)
  | l :: ls => ap (ap (pure (@cons B)) (f l)) (mapT_list f ls)
  end.

Fixpoint anyb {T : Type} (p : T -> bool) (ls : list T) : bool :=
  match ls with
  | nil => false
  | l :: ls => if p l then true else anyb p ls
  end.

Section AllbLemmas.

Context {T : Type}.

Variable p : T -> bool.

End AllbLemmas.

Section AnybLemmas.

Context {T : Type}.

Variable p : T -> bool.

End AnybLemmas.

Section RListLenLemmas.

Context {T : Type}.

End RListLenLemmas.

Section ListEqbLemmas.

Context {T : Type}.

Context {ED : RelDec (@eq T)}.

Hypothesis rel_dec_eq_true : forall x y : T, rel_dec x y = true <-> x = y.

End ListEqbLemmas.

Section MapTListLemmas.

Context {F : Type -> Type}.

Context {AF : Applicative F}.

Context {A B : Type}.

Variable f : A -> F B.


(* Extracted target lemma. *)
Theorem mapT_list_ext :
    forall g ls,
      (forall x, f x = g x) ->
      mapT_list f ls = mapT_list g ls.
  Proof.
    intros g ls Hfg.
    induction ls as [| x xs IH]; simpl.
    - reflexivity.
    - rewrite Hfg.
      rewrite IH.
      reflexivity.
  Qed.

End MapTListLemmas.
End CoqLoad_3707b3aea465.
