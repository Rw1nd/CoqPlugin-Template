(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_isomorphism
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a59d0fa7e13.
Require Import ExtLib.Core.Any.

Require Import Coq.Logic.FunctionalExtensionality.

Class CoPFunctor@{d c p} (F : Type@{d} -> Type@{c}) : Type :=
{
  CoFunP : Type@{d} -> Type@{p};
  copfmap : forall {A B : Type@{d}} {P : CoFunP B}, (B -> A) -> F A -> F B
}.

Class CoFunctor@{d c} (F : Type@{d} -> Type@{c}) : Type :=
{
  cofmap : forall {A B : Type@{d}}, (B -> A) -> F A -> F B
}.

Theorem cofmap_retraction :
  forall (F : Type -> Type) (CF : CoFunctor F),
    (forall (A : Type) (x : F A), @cofmap F CF A A (@id A) x = x) ->
    (forall (A B C : Type) (f : B -> A) (g : C -> B) (x : F A),
        @cofmap F CF A C (fun c => f (g c)) x =
        @cofmap F CF B C g (@cofmap F CF A B f x)) ->
    (forall (A B : Type) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @cofmap F CF A B f x = @cofmap F CF A B g x) ->
    forall (A B : Type) (f : B -> A) (g : A -> B) (x : F A),
      (forall a : A, f (g a) = a) ->
      @cofmap F CF B A g (@cofmap F CF A B f x) = x.
Proof.
  intros F CF Hid Hcomp Hext A B f g x Hinv.
  rewrite <- (Hcomp A B A f g x).
  transitivity (@cofmap F CF A A (@id A) x).
  - eapply Hext.
    + exact Hinv.
  - apply Hid.
Qed.

Theorem cofmap_section :
  forall (F : Type -> Type) (CF : CoFunctor F),
    (forall (A : Type) (x : F A), @cofmap F CF A A (@id A) x = x) ->
    (forall (A B C : Type) (f : B -> A) (g : C -> B) (x : F A),
        @cofmap F CF A C (fun c => f (g c)) x =
        @cofmap F CF B C g (@cofmap F CF A B f x)) ->
    (forall (A B : Type) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @cofmap F CF A B f x = @cofmap F CF A B g x) ->
    forall (A B : Type) (f : B -> A) (g : A -> B) (y : F B),
      (forall b : B, g (f b) = b) ->
      @cofmap F CF A B f (@cofmap F CF B A g y) = y.
Proof.
  intros F CF Hid Hcomp Hext A B f g y Hinv.
  rewrite <- (Hcomp B A B g f y).
  transitivity (@cofmap F CF B B (@id B) y).
  - eapply Hext.
    + exact Hinv.
  - apply Hid.
Qed.


(* Extracted target lemma. *)
Theorem cofmap_isomorphism :
  forall (F : Type -> Type) (CF : CoFunctor F)
         (Hid : forall (A : Type) (x : F A), @cofmap F CF A A (@id A) x = x)
         (Hcomp : forall (A B C : Type) (f : B -> A) (g : C -> B) (x : F A),
             @cofmap F CF A C (fun c => f (g c)) x =
             @cofmap F CF B C g (@cofmap F CF A B f x))
         (Hext : forall (A B : Type) (f g : B -> A),
             (forall b : B, f b = g b) ->
             forall x : F A, @cofmap F CF A B f x = @cofmap F CF A B g x)
         (A B : Type) (f : B -> A) (g : A -> B),
      (forall a : A, f (g a) = a) ->
      (forall b : B, g (f b) = b) ->
      (forall x : F A, @cofmap F CF B A g (@cofmap F CF A B f x) = x) /\
      (forall y : F B, @cofmap F CF A B f (@cofmap F CF B A g y) = y).
Proof.
  intros F CF Hid Hcomp Hext A B f g Hfg Hgf.
  split; intro z.
  - eapply (cofmap_retraction F CF); eauto.
  - eapply (cofmap_section F CF); eauto.
Qed.

End CoqLoad_9a59d0fa7e13.
