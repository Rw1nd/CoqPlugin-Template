(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_arrow_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a5ce158360c.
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

Instance CoFunctor_arrow (R : Type) : CoFunctor (fun A => A -> R) :=
{
  cofmap := fun A B f h => fun b => h (f b)
}.


(* Extracted target lemma. *)
Theorem cofmap_arrow_id :
  forall (R A : Type) (h : A -> R),
    @cofmap (fun X => X -> R) (CoFunctor_arrow R) A A (@id A) h = h.
Proof.
  intros R A h.
  apply functional_extensionality.
  intro a.
  reflexivity.
Qed.

End CoqLoad_9a5ce158360c.
