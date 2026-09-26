(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_pred_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_99e77ae6c119.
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
Theorem cofmap_pred_iff :
  forall (A B : Type) (f : B -> A) (P : A -> Prop) (b : B),
    @cofmap (fun X => X -> Prop) (CoFunctor_arrow Prop) A B f P b <-> P (f b).
Proof.
  intros A B f P b.
  cbn.
  split; trivial.
Qed.

End CoqLoad_99e77ae6c119.
