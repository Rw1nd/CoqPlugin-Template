(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_respect_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9de62cf0bca4.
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
Theorem copfmap_respect_eq :
  forall (F : Type -> Type) (CPF : CoPFunctor F)
         (A B : Type) (P : @CoFunP F CPF B) (f : B -> A) (x y : F A),
    x = y ->
    @copfmap F CPF A B P f x = @copfmap F CPF A B P f y.
Proof.
  intros F CPF A B P f x y H.
  subst y.
  reflexivity.
Qed.

End CoqLoad_9de62cf0bca4.
