(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_proof_irrelevance_from_CoFunP_irrelevance
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_414458325427.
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
Theorem copfmap_proof_irrelevance_from_CoFunP_irrelevance :
  forall (F : Type -> Type) (CPF : CoPFunctor F),
    (forall (A : Type) (P Q : @CoFunP F CPF A), P = Q) ->
    forall (A B : Type) (P Q : @CoFunP F CPF B) (f : B -> A) (x : F A),
      @copfmap F CPF A B P f x = @copfmap F CPF A B Q f x.
Proof.
  intros F CPF Hirr A B P Q f x.
  specialize (Hirr B P Q).
  subst Q.
  reflexivity.
Qed.

End CoqLoad_414458325427.
