(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_id_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_98abf7b51d4c.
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
Theorem copfmap_id_function :
  forall (F : Type -> Type) (CPF : CoPFunctor F),
    (forall (A : Type) (P : @CoFunP F CPF A) (x : F A),
        @copfmap F CPF A A P (@id A) x = x) ->
    forall (A : Type) (P : @CoFunP F CPF A),
      @copfmap F CPF A A P (@id A) = @id (F A).
Proof.
  intros F CPF Hid A P.
  apply functional_extensionality.
  intro x.
  apply Hid.
Qed.

End CoqLoad_98abf7b51d4c.
