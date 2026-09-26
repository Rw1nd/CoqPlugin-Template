(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_71_theories_Structures_CoMonad.v
   Target lemma: cm_cobind_coret_fun
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_57477410b600.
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

Lemma cm_cobind_coret :
  forall (A : Type) (x : m A),
    cobind coret x = x.
Proof.
  intros A x.
  unfold coret, cobind.
  apply cm_right_counit_law.
Qed.


(* Extracted target lemma. *)
Lemma cm_cobind_coret_fun :
  forall (A : Type),
    cobind (@coret m CM A) = (fun x : m A => x).
Proof.
  intros A.
  extensionality x.
  apply cm_cobind_coret.
Qed.

End CoMonadFacts.
End CoqLoad_57477410b600.
