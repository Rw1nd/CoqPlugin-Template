(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_42_theories_Programming_Injection.v
   Target lemma: compose_reflects_predicate
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_13bd53e34edb.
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


(* Extracted target lemma. *)
Theorem compose_reflects_predicate :
  forall (A B C : Type)
         (P : A -> Prop) (Q : B -> Prop) (R : C -> Prop)
         (f : A -> B) (g : B -> C),
    ReflectsPred P Q f ->
    ReflectsPred Q R g ->
    ReflectsPred P R (fun a => g (f a)).
Proof.
  intros A B C P Q R f g Hf Hg.
  unfold ReflectsPred in *.
  intros a Ha.
  apply Hf.
  apply Hg.
  exact Ha.
Qed.

End CoqLoad_13bd53e34edb.
