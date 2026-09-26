(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_45_theories_Data_PreFun.v
   Target lemma: compose_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cabebc4795ea.
From Coq.Classes Require Import Morphisms.

From Coq.Relations Require Import Relations.

From Coq.Logic Require Import FunctionalExtensionality.

Definition Fun@{d c} (A : Type@{d}) (B : Type@{c}) := A -> B.

Definition compose@{uA uB uC} {A : Type@{uA}} {B : Type@{uB}}
  {C : Type@{uC}} (g : B -> C) (f : A -> B) : A -> C :=
  fun x => g (f x).

Definition pointwise_eq {A B : Type} (f g : A -> B) : Prop :=
  forall x, f x = g x.

Definition is_injective {A B : Type} (f : A -> B) : Prop :=
  forall x y, f x = f y -> x = y.

Definition is_surjective {A B : Type} (f : A -> B) : Prop :=
  forall y, exists x, f x = y.

Definition is_bijective {A B : Type} (f : A -> B) : Prop :=
  is_injective f /\ is_surjective f.

Definition is_left_inverse {A B : Type} (g : B -> A) (f : A -> B) : Prop :=
  forall x, g (f x) = x.

Definition is_right_inverse {A B : Type} (g : B -> A) (f : A -> B) : Prop :=
  forall y, f (g y) = y.

Definition refines {A B : Type} (f_impl f_spec : A -> B) : Prop :=
  forall x, f_impl x = f_spec x.

Definition satisfies {A B : Type} (P : A -> Prop) (Q : B -> Prop) (f : A -> B) : Prop :=
  forall x, P x -> Q (f x).

Definition preimage {A B : Type} (f : A -> B) (Q : B -> Prop) : A -> Prop :=
  fun x => Q (f x).

Lemma pointwise_eq_eq {A B : Type} (f g : A -> B) :
  pointwise_eq f g -> f = g.
Proof.
  intro H.
  apply functional_extensionality.
  exact H.
Qed.

Lemma compose_ext_pointwise {A B C : Type}
  (g g' : B -> C) (f f' : A -> B) :
  pointwise_eq g g' ->
  pointwise_eq f f' ->
  pointwise_eq (compose g f) (compose g' f').
Proof.
  intros Hg Hf x.
  unfold compose.
  rewrite (Hf x).
  rewrite (Hg (f' x)).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma compose_ext {A B C : Type}
  (g g' : B -> C) (f f' : A -> B) :
  pointwise_eq g g' ->
  pointwise_eq f f' ->
  compose g f = compose g' f'.
Proof.
  intros Hg Hf.
  apply pointwise_eq_eq.
  apply compose_ext_pointwise; assumption.
Qed.

End CoqLoad_cabebc4795ea.
