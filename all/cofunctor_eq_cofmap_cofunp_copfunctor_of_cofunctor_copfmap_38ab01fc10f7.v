(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: CoPFunctor_of_CoFunctor_comp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_38ab01fc10f7.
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
Theorem CoPFunctor_of_CoFunctor_comp :
  forall (F : Type -> Type) (CF : CoFunctor F),
    (forall (A B C : Type) (f : B -> A) (g : C -> B) (x : F A),
        @cofmap F CF A C (fun c => f (g c)) x =
        @cofmap F CF B C g (@cofmap F CF A B f x)) ->
    forall (A B C : Type)
           (PB : @CoFunP F (CoPFunctor_of_CoFunctor F CF) B)
           (PC : @CoFunP F (CoPFunctor_of_CoFunctor F CF) C)
           (f : B -> A) (g : C -> B) (x : F A),
      @copfmap F (CoPFunctor_of_CoFunctor F CF) A C PC (fun c => f (g c)) x =
      @copfmap F (CoPFunctor_of_CoFunctor F CF) B C PC g
        (@copfmap F (CoPFunctor_of_CoFunctor F CF) A B PB f x).
Proof.
  intros F CF Hcomp A B C PB PC f g x.
  apply Hcomp.
Qed.

End CoqLoad_38ab01fc10f7.
