(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_42_theories_Programming_Injection.v
   Target lemma: right_inverse_gives_image
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aa1d02ec1b70.
Require Import Coq.Strings.Ascii.

Require Import Coq.Strings.String.

Class Injection (x : Type) (t : Type) :=
  inject : x -> t.

Definition Injective {A B : Type} (f : A -> B) : Prop :=
  forall a b : A, f a = f b -> a = b.

Definition LeftInverse {A B : Type} (g : B -> A) (f : A -> B) : Prop :=
  forall a : A, g (f a) = a.

Definition RightInverse {A B : Type} (g : B -> A) (f : A -> B) : Prop :=
  forall b : B, f (g b) = b.

Definition InImage {A B : Type} (f : A -> B) (b : B) : Prop :=
  exists a : A, f a = b.

Definition PreservesPred {A B : Type}
  (P : A -> Prop) (Q : B -> Prop) (f : A -> B) : Prop :=
  forall a : A, P a -> Q (f a).

Definition ReflectsPred {A B : Type}
  (P : A -> Prop) (Q : B -> Prop) (f : A -> B) : Prop :=
  forall a : A, Q (f a) -> P a.

Definition PreservesRel {A B : Type}
  (R : A -> A -> Prop) (S : B -> B -> Prop) (f : A -> B) : Prop :=
  forall a b : A, R a b -> S (f a) (f b).

Definition ReflectsRel {A B : Type}
  (R : A -> A -> Prop) (S : B -> B -> Prop) (f : A -> B) : Prop :=
  forall a b : A, S (f a) (f b) -> R a b.

Definition PreservesUnOp {A B : Type}
  (opA : A -> A) (opB : B -> B) (f : A -> B) : Prop :=
  forall a : A, f (opA a) = opB (f a).

Definition PreservesBinOp {A B : Type}
  (opA : A -> A -> A) (opB : B -> B -> B) (f : A -> B) : Prop :=
  forall a b : A, f (opA a b) = opB (f a) (f b).

Definition PreservesConst {A B : Type}
  (cA : A) (cB : B) (f : A -> B) : Prop :=
  f cA = cB.

Theorem right_inverse_has_preimage :
  forall (A B : Type) (f : A -> B) (g : B -> A),
    RightInverse g f ->
    forall b : B, InImage f b.
Proof.
  intros A B f g Hright b.
  exists (g b).
  apply Hright.
Qed.


(* Extracted target lemma. *)
Theorem right_inverse_gives_image :
  forall (x t : Type) (I : Injection x t) (project : t -> x),
    RightInverse project (@inject x t I) ->
    forall y : t, InImage (@inject x t I) y.
Proof.
  intros x t I project Hright.
  exact (right_inverse_has_preimage x t (@inject x t I) project Hright).
Qed.

End CoqLoad_aa1d02ec1b70.
