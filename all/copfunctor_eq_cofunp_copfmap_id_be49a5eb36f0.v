(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_retraction
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_be49a5eb36f0.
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
Theorem copfmap_retraction :
  forall (F : Type -> Type) (CPF : CoPFunctor F),
    (forall (A : Type) (PA : @CoFunP F CPF A) (x : F A),
        @copfmap F CPF A A PA (@id A) x = x) ->
    (forall (A B C : Type) (PB : @CoFunP F CPF B) (PC : @CoFunP F CPF C)
            (f : B -> A) (g : C -> B) (x : F A),
        @copfmap F CPF A C PC (fun c => f (g c)) x =
        @copfmap F CPF B C PC g (@copfmap F CPF A B PB f x)) ->
    (forall (A B : Type) (PB : @CoFunP F CPF B) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @copfmap F CPF A B PB f x = @copfmap F CPF A B PB g x) ->
    forall (A B : Type) (PA : @CoFunP F CPF A) (PB : @CoFunP F CPF B)
           (f : B -> A) (g : A -> B) (x : F A),
      (forall a : A, f (g a) = a) ->
      @copfmap F CPF B A PA g (@copfmap F CPF A B PB f x) = x.
Proof.
  intros F CPF Hid Hcomp Hext A B PA PB f g x Hinv.
  rewrite <- (Hcomp A B A PB PA f g x).
  transitivity (@copfmap F CPF A A PA (@id A) x).
  - eapply Hext.
    + exact Hinv.
  - apply Hid.
Qed.

End CoqLoad_be49a5eb36f0.
