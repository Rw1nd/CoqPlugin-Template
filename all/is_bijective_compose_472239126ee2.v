(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_45_theories_Data_PreFun.v
   Target lemma: compose_bijective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_472239126ee2.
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

Lemma compose_injective {A B C : Type} (f : A -> B) (g : B -> C) :
  is_injective f ->
  is_injective g ->
  is_injective (compose g f).
Proof.
  intros Hf Hg x y H.
  apply Hf.
  apply Hg.
  exact H.
Qed.

Lemma compose_surjective {A B C : Type} (f : A -> B) (g : B -> C) :
  is_surjective f ->
  is_surjective g ->
  is_surjective (compose g f).
Proof.
  intros Hf Hg z.
  destruct (Hg z) as [y Hy].
  destruct (Hf y) as [x Hx].
  exists x.
  unfold compose.
  rewrite Hx.
  exact Hy.
Qed.


(* Extracted target lemma. *)
Lemma compose_bijective {A B C : Type} (f : A -> B) (g : B -> C) :
  is_bijective f ->
  is_bijective g ->
  is_bijective (compose g f).
Proof.
  intros [Hif Hsf] [Hig Hsg].
  split.
  - apply compose_injective; assumption.
  - apply compose_surjective; assumption.
Qed.

End CoqLoad_472239126ee2.
