(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: CoFunctor_of_CoPFunctor_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b29b7180069c.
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

Instance CoFunctor_of_CoPFunctor
  (F : Type -> Type) (CPF : CoPFunctor F)
  (inh : forall A : Type, @CoFunP F CPF A) : CoFunctor F :=
{
  cofmap := fun A B f x => @copfmap F CPF A B (inh B) f x
}.

Instance CoPFunctor_of_CoFunctor
  (F : Type -> Type) (CF : CoFunctor F) : CoPFunctor F :=
{
  CoFunP := fun _ => unit;
  copfmap := fun A B _ f x => @cofmap F CF A B f x
}.


(* Extracted target lemma. *)
Theorem CoFunctor_of_CoPFunctor_ext :
  forall (F : Type -> Type) (CPF : CoPFunctor F)
         (inh : forall A : Type, @CoFunP F CPF A),
    (forall (A B : Type) (PB : @CoFunP F CPF B) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @copfmap F CPF A B PB f x = @copfmap F CPF A B PB g x) ->
    forall (A B : Type) (f g : B -> A),
      (forall b : B, f b = g b) ->
      forall x : F A,
        @cofmap F (CoFunctor_of_CoPFunctor F CPF inh) A B f x =
        @cofmap F (CoFunctor_of_CoPFunctor F CPF inh) A B g x.
Proof.
  intros F CPF inh Hext A B f g Hfg x.
  exact (Hext A B (inh B) f g Hfg x).
Qed.

End CoqLoad_b29b7180069c.
