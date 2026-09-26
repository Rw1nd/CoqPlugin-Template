(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_71_theories_Structures_CoMonad.v
   Target lemma: cm_coret_comonad_duplicate
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_53a324f0a4f3.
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

Lemma cm_extract_comonad_duplicate :
  forall (A : Type) (x : m A),
    extract (comonad_duplicate x) = x.
Proof.
  intros A x.
  unfold comonad_duplicate.
  apply cm_left_counit_law.
Qed.


(* Extracted target lemma. *)
Lemma cm_coret_comonad_duplicate :
  forall (A : Type) (x : m A),
    coret (comonad_duplicate x) = x.
Proof.
  intros A x.
  unfold coret.
  apply cm_extract_comonad_duplicate.
Qed.

End CoMonadFacts.
End CoqLoad_53a324f0a4f3.
