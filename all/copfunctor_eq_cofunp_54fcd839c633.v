(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: CoFunP_transport_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54fcd839c633.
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
Theorem CoFunP_transport_eq :
  forall (F : Type -> Type) (CPF : CoPFunctor F)
         (A B : Type),
    A = B ->
    @CoFunP F CPF A ->
    @CoFunP F CPF B.
Proof.
  intros F CPF A B H p.
  subst B.
  exact p.
Qed.

End CoqLoad_54fcd839c633.
