(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9dcaab2cfd56.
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
Theorem cofmap_ext :
  forall (F : Type -> Type) (CF : CoFunctor F),
    (forall (A B : Type) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @cofmap F CF A B f x = @cofmap F CF A B g x) ->
    forall (A B : Type) (f g : B -> A),
      (forall b : B, f b = g b) ->
      forall x : F A, @cofmap F CF A B f x = @cofmap F CF A B g x.
Proof.
  intros F CF H A B f g Hfg x.
  eapply H.
  exact Hfg.
Qed.

End CoqLoad_9dcaab2cfd56.
