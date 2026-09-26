(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_71_theories_Structures_CoMonad.v
   Target lemma: cm_cobind_extensional_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fde84474aeb3.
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

Lemma cm_extend_extensional_pointwise :
  forall (A B : Type) (f g : m A -> B) (x : m A),
    (forall y, f y = g y) ->
    extend f x = extend g x.
Proof.
  intros A B f g x Hfg.
  assert (f = g) as H.
  {
    extensionality y.
    apply Hfg.
  }
  subst.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma cm_cobind_extensional_pointwise :
  forall (A B : Type) (f g : m A -> B) (x : m A),
    (forall y, f y = g y) ->
    cobind f x = cobind g x.
Proof.
  intros A B f g x Hfg.
  unfold cobind.
  apply cm_extend_extensional_pointwise.
  exact Hfg.
Qed.

End CoMonadFacts.
End CoqLoad_fde84474aeb3.
