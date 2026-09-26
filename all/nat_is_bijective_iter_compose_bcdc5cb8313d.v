(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_83_theories_Data_Fun.v
   Target lemma: iter_compose_bijective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bcdc5cb8313d.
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

Lemma monoid_compose_injective :
  forall T (f g : T -> T),
    is_injective f ->
    is_injective g ->
    is_injective (monoid_plus (Monoid_compose T) g f).
Proof.
  intros T f g Hf Hg x y Hxy.
  apply Hf.
  apply Hg.
  exact Hxy.
Qed.

Lemma monoid_compose_surjective :
  forall T (f g : T -> T),
    is_surjective f ->
    is_surjective g ->
    is_surjective (monoid_plus (Monoid_compose T) g f).
Proof.
  intros T f g Hf Hg y.
  destruct (Hg y) as [z Hz].
  destruct (Hf z) as [x Hx].
  exists x.
  cbn.
  rewrite Hx.
  exact Hz.
Qed.

Lemma iter_compose_injective :
  forall T n (f : T -> T),
    is_injective f ->
    is_injective (iter_compose n f).
Proof.
  intros T n.
  induction n as [|n IH].
  - intros f Hf.
    simpl.
    apply unit_injective.
  - intros f Hf.
    simpl.
    apply monoid_compose_injective.
    + apply IH.
      exact Hf.
    + exact Hf.
Qed.

Lemma iter_compose_surjective :
  forall T n (f : T -> T),
    is_surjective f ->
    is_surjective (iter_compose n f).
Proof.
  intros T n.
  induction n as [|n IH].
  - intros f Hf.
    simpl.
    apply unit_surjective.
  - intros f Hf.
    simpl.
    apply monoid_compose_surjective.
    + apply IH.
      exact Hf.
    + exact Hf.
Qed.


(* Extracted target lemma. *)
Lemma iter_compose_bijective :
  forall T n (f : T -> T),
    is_bijective f ->
    is_bijective (iter_compose n f).
Proof.
  intros T n f [Hinj Hsurj].
  split.
  - apply iter_compose_injective.
    exact Hinj.
  - apply iter_compose_surjective.
    exact Hsurj.
Qed.

End CoqLoad_bcdc5cb8313d.
