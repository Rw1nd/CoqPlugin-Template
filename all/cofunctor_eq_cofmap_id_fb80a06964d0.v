(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_retraction
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fb80a06964d0.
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


(* Extracted target lemma. *)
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

End CoqLoad_fb80a06964d0.
