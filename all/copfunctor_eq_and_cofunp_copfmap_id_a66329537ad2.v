(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_isomorphism
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a66329537ad2.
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

Theorem copfmap_section :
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
           (f : B -> A) (g : A -> B) (y : F B),
      (forall b : B, g (f b) = b) ->
      @copfmap F CPF A B PB f (@copfmap F CPF B A PA g y) = y.
Proof.
  intros F CPF Hid Hcomp Hext A B PA PB f g y Hinv.
  rewrite <- (Hcomp B A B PA PB g f y).
  transitivity (@copfmap F CPF B B PB (@id B) y).
  - eapply Hext.
    + exact Hinv.
  - apply Hid.
Qed.


(* Extracted target lemma. *)
Theorem copfmap_isomorphism :
  forall (F : Type -> Type) (CPF : CoPFunctor F)
         (Hid : forall (A : Type) (PA : @CoFunP F CPF A) (x : F A),
             @copfmap F CPF A A PA (@id A) x = x)
         (Hcomp : forall (A B C : Type) (PB : @CoFunP F CPF B) (PC : @CoFunP F CPF C)
                          (f : B -> A) (g : C -> B) (x : F A),
             @copfmap F CPF A C PC (fun c => f (g c)) x =
             @copfmap F CPF B C PC g (@copfmap F CPF A B PB f x))
         (Hext : forall (A B : Type) (PB : @CoFunP F CPF B) (f g : B -> A),
             (forall b : B, f b = g b) ->
             forall x : F A, @copfmap F CPF A B PB f x = @copfmap F CPF A B PB g x)
         (A B : Type) (PA : @CoFunP F CPF A) (PB : @CoFunP F CPF B)
         (f : B -> A) (g : A -> B),
      (forall a : A, f (g a) = a) ->
      (forall b : B, g (f b) = b) ->
      (forall x : F A, @copfmap F CPF B A PA g (@copfmap F CPF A B PB f x) = x) /\
      (forall y : F B, @copfmap F CPF A B PB f (@copfmap F CPF B A PA g y) = y).
Proof.
  intros F CPF Hid Hcomp Hext A B PA PB f g Hfg Hgf.
  split; intro z.
  - eapply (copfmap_retraction F CPF); eauto.
  - eapply (copfmap_section F CPF); eauto.
Qed.

End CoqLoad_a66329537ad2.
