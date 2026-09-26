(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_45_theories_Data_PreFun.v
   Target lemma: inverse_bijective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d1544a2103c1.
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

Lemma left_inverse_injective {A B : Type} (f : A -> B) (g : B -> A) :
  is_left_inverse g f ->
  is_injective f.
Proof.
  intros H x y Hxy.
  apply (f_equal g) in Hxy.
  rewrite (H x) in Hxy.
  rewrite (H y) in Hxy.
  exact Hxy.
Qed.

Lemma right_inverse_surjective {A B : Type} (f : A -> B) (g : B -> A) :
  is_right_inverse g f ->
  is_surjective f.
Proof.
  intros H y.
  exists (g y).
  apply H.
Qed.


(* Extracted target lemma. *)
Lemma inverse_bijective {A B : Type} (f : A -> B) (g : B -> A) :
  is_left_inverse g f ->
  is_right_inverse g f ->
  is_bijective f.
Proof.
  intros Hleft Hright.
  split.
  - apply left_inverse_injective with (g := g).
    exact Hleft.
  - apply right_inverse_surjective with (g := g).
    exact Hright.
Qed.

End CoqLoad_d1544a2103c1.
