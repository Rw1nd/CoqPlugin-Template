(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_71_theories_Structures_CoMonad.v
   Target lemma: cm_cokleisli_associativity
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ba2c84601e7c.
Require Import Coq.Logic.FunctionalExtensionality.

Require Import ExtLib.Structures.CoMonad.

Class LawfulCoMonad (m : Type -> Type) (CM : CoMonad m) : Prop := {
  cm_left_counit_law :
    forall (A B : Type) (f : m A -> B) (x : m A),
      extract (extend f x) = f x;
  cm_right_counit_law :
    forall (A : Type) (x : m A),
      extend (@extract m CM A) x = x;
  cm_assoc_law :
    forall (A B C : Type) (f : m A -> B) (g : m B -> C) (x : m A),
      extend g (extend f x) = extend (fun y => g (extend f y)) x
}.

Definition comonad_duplicate
  {m : Type -> Type} {CM : CoMonad m} {A : Type}
  : m A -> m (m A) :=
  extend (A:=A) (B:=m A) (fun x => x).

Definition cokleisli_compose
  {m : Type -> Type} {CM : CoMonad m}
  {A B C : Type}
  (g : m B -> C) (f : m A -> B)
  : m A -> C :=
  fun x => g (extend (A:=A) (B:=B) f x).

Section CoMonadFacts.

Context {m : Type -> Type}.

Context {CM : CoMonad m}.

Context {LCM : LawfulCoMonad m CM}.

Lemma cm_cokleisli_associativity_pointwise :
  forall (A B C D : Type)
         (h : m C -> D) (g : m B -> C) (f : m A -> B) (x : m A),
    cokleisli_compose h (cokleisli_compose g f) x =
    cokleisli_compose (cokleisli_compose h g) f x.
Proof.
  intros A B C D h g f x.
  unfold cokleisli_compose.
  rewrite (cm_assoc_law A B C f g x).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma cm_cokleisli_associativity :
  forall (A B C D : Type)
         (h : m C -> D) (g : m B -> C) (f : m A -> B),
    cokleisli_compose h (cokleisli_compose g f) =
    cokleisli_compose (cokleisli_compose h g) f.
Proof.
  intros A B C D h g f.
  extensionality x.
  apply cm_cokleisli_associativity_pointwise.
Qed.

End CoMonadFacts.
End CoqLoad_ba2c84601e7c.
