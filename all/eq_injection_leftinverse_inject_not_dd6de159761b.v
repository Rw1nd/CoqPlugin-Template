(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_42_theories_Programming_Injection.v
   Target lemma: left_inverse_preserves_disequality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dd6de159761b.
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

Theorem left_inverse_is_injective :
  forall (A B : Type) (f : A -> B) (g : B -> A),
    LeftInverse g f ->
    Injective f.
Proof.
  intros A B f g Hleft.
  unfold LeftInverse in Hleft.
  unfold Injective.
  intros a b H.
  rewrite <- (Hleft a).
  rewrite <- (Hleft b).
  rewrite H.
  reflexivity.
Qed.

Theorem left_inverse_implies_injective :
  forall (x t : Type) (I : Injection x t) (project : t -> x),
    LeftInverse project (@inject x t I) ->
    Injective (@inject x t I).
Proof.
  intros x t I project Hleft.
  exact (left_inverse_is_injective x t (@inject x t I) project Hleft).
Qed.


(* Extracted target lemma. *)
Theorem left_inverse_preserves_disequality :
  forall (x t : Type) (I : Injection x t) (project : t -> x),
    LeftInverse project (@inject x t I) ->
    forall a b : x, a <> b -> @inject x t I a <> @inject x t I b.
Proof.
  intros x t I project Hleft a b Hneq Heq.
  apply Hneq.
  apply (left_inverse_implies_injective x t I project Hleft).
  exact Heq.
Qed.

End CoqLoad_dd6de159761b.
