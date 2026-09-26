(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_83_theories_Data_Fun.v
   Target lemma: iter_compose_monotone
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5634dda7abad.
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

Lemma unit_monotone :
  forall T (R : T -> T -> Prop),
    is_monotone R (monoid_unit (Monoid_compose T)).
Proof.
  intros T R x y Hxy.
  exact Hxy.
Qed.

Lemma monotone_compose :
  forall T (R : T -> T -> Prop) (f g : T -> T),
    is_monotone R f ->
    is_monotone R g ->
    is_monotone R (monoid_plus (Monoid_compose T) g f).
Proof.
  intros T R f g Hf Hg x y Hxy.
  apply Hg.
  apply Hf.
  exact Hxy.
Qed.


(* Extracted target lemma. *)
Lemma iter_compose_monotone :
  forall T (R : T -> T -> Prop) n (f : T -> T),
    is_monotone R f ->
    is_monotone R (iter_compose n f).
Proof.
  intros T R n.
  induction n as [|n IH].
  - intros f Hf.
    simpl.
    apply unit_monotone.
  - intros f Hf.
    simpl.
    apply monotone_compose.
    + apply IH.
      exact Hf.
    + exact Hf.
Qed.

End CoqLoad_5634dda7abad.
