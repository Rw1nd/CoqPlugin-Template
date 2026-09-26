(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_respect_proof_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bfc39bb4a680.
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
Theorem copfmap_respect_proof_eq :
  forall (F : Type -> Type) (CPF : CoPFunctor F)
         (A B : Type) (P Q : @CoFunP F CPF B) (f : B -> A) (x : F A),
    P = Q ->
    @copfmap F CPF A B P f x = @copfmap F CPF A B Q f x.
Proof.
  intros F CPF A B P Q f x H.
  subst Q.
  reflexivity.
Qed.

End CoqLoad_bfc39bb4a680.
