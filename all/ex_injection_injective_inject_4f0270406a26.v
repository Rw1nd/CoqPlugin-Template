(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_42_theories_Programming_Injection.v
   Target lemma: composition_of_injective_injections_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4f0270406a26.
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

Theorem compose_injective :
  forall (A B C : Type) (f : A -> B) (g : B -> C),
    Injective f ->
    Injective g ->
    Injective (fun a => g (f a)).
Proof.
  intros A B C f g Hf Hg.
  unfold Injective in *.
  intros a b H.
  apply Hf.
  apply Hg.
  exact H.
Qed.


(* Extracted target lemma. *)
Theorem composition_of_injective_injections_exists :
  forall (x y t : Type) (Ixy : Injection x y) (Iyt : Injection y t),
    Injective (@inject x y Ixy) ->
    Injective (@inject y t Iyt) ->
    exists Ixt : Injection x t, Injective (@inject x t Ixt).
Proof.
  intros x y t Ixy Iyt Hxy Hyt.
  exists (fun a : x => @inject y t Iyt (@inject x y Ixy a)).
  exact (compose_injective x y t (@inject x y Ixy) (@inject y t Iyt) Hxy Hyt).
Qed.

End CoqLoad_4f0270406a26.
