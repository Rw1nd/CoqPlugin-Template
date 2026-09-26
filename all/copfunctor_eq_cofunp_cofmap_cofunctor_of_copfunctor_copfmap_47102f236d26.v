(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_of_copfmap_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47102f236d26.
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
Theorem cofmap_of_copfmap_eq :
  forall (F : Type -> Type) (CPF : CoPFunctor F)
         (inh : forall A : Type, @CoFunP F CPF A)
         (A B : Type) (f : B -> A) (x : F A),
    @cofmap F (CoFunctor_of_CoPFunctor F CPF inh) A B f x =
    @copfmap F CPF A B (inh B) f x.
Proof.
  intros F CPF inh A B f x.
  reflexivity.
Qed.

End CoqLoad_47102f236d26.
