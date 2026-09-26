(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: CoFunctor_of_CoPFunctor_comp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_858f65d20177.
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
Theorem CoFunctor_of_CoPFunctor_comp :
  forall (F : Type -> Type) (CPF : CoPFunctor F)
         (inh : forall A : Type, @CoFunP F CPF A),
    (forall (A B C : Type) (PB : @CoFunP F CPF B) (PC : @CoFunP F CPF C)
            (f : B -> A) (g : C -> B) (x : F A),
        @copfmap F CPF A C PC (fun c => f (g c)) x =
        @copfmap F CPF B C PC g (@copfmap F CPF A B PB f x)) ->
    forall (A B C : Type) (f : B -> A) (g : C -> B) (x : F A),
      @cofmap F (CoFunctor_of_CoPFunctor F CPF inh) A C (fun c => f (g c)) x =
      @cofmap F (CoFunctor_of_CoPFunctor F CPF inh) B C g
        (@cofmap F (CoFunctor_of_CoPFunctor F CPF inh) A B f x).
Proof.
  intros F CPF inh Hcomp A B C f g x.
  exact (Hcomp A B C (inh B) (inh C) f g x).
Qed.

End CoqLoad_858f65d20177.
