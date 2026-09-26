(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_83_theories_Data_Fun.v
   Target lemma: unit_bijective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7fe4537ea166.
Require Import ExtLib.Data.PreFun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.Applicative.

Require Import ExtLib.Structures.CoFunctor.

Require Import ExtLib.Structures.Monoid.

Export PreFun.

Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Definition Monoid_compose T : Monoid (T -> T) :=
  {| monoid_plus := fun g f x => g (f x); monoid_unit := fun x => x |}.

Definition pointwise_eq {A B : Type} (f g : A -> B) : Prop :=
  forall x, f x = g x.

Definition preserves {T : Type} (P : T -> Prop) (f : T -> T) : Prop :=
  forall x, P x -> P (f x).

Definition maps_to {T : Type} (P Q : T -> Prop) (f : T -> T) : Prop :=
  forall x, P x -> Q (f x).

Definition commute {T : Type} (f g : T -> T) : Prop :=
  forall x, f (g x) = g (f x).

Definition is_injective {T : Type} (f : T -> T) : Prop :=
  forall x y, f x = f y -> x = y.

Definition is_surjective {T : Type} (f : T -> T) : Prop :=
  forall y, exists x, f x = y.

Definition is_bijective {T : Type} (f : T -> T) : Prop :=
  is_injective f /\ is_surjective f.

Definition is_left_inverse {T : Type} (g f : T -> T) : Prop :=
  forall x, g (f x) = x.

Definition is_right_inverse {T : Type} (g f : T -> T) : Prop :=
  forall x, f (g x) = x.

Definition is_monotone {T : Type} (R : T -> T -> Prop) (f : T -> T) : Prop :=
  forall x y, R x y -> R (f x) (f y).

Definition is_idempotent {T : Type} (f : T -> T) : Prop :=
  forall x, f (f x) = f x.

Definition fold_compose {T : Type} (fs : list (T -> T)) : T -> T :=
  fold_right (monoid_plus (Monoid_compose T))
             (monoid_unit (Monoid_compose T)) fs.

Fixpoint iter_compose {T : Type} (n : nat) (f : T -> T) : T -> T :=
  match n with
  | O => monoid_unit (Monoid_compose T)
  | S n' => monoid_plus (Monoid_compose T) f (iter_compose n' f)
  end.

Lemma unit_injective :
  forall T,
    is_injective (monoid_unit (Monoid_compose T)).
Proof.
  intros T x y H.
  exact H.
Qed.

Lemma unit_surjective :
  forall T,
    is_surjective (monoid_unit (Monoid_compose T)).
Proof.
  intros T y.
  exists y.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma unit_bijective :
  forall T,
    is_bijective (monoid_unit (Monoid_compose T)).
Proof.
  intros T.
  split.
  - apply unit_injective.
  - apply unit_surjective.
Qed.

End CoqLoad_7fe4537ea166.
