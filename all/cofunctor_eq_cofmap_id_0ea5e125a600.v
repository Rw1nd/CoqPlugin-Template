(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_id_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0ea5e125a600.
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
Theorem cofmap_id_function :
  forall (F : Type -> Type) (CF : CoFunctor F),
    (forall (A : Type) (x : F A), @cofmap F CF A A (@id A) x = x) ->
    forall (A : Type),
      @cofmap F CF A A (@id A) = @id (F A).
Proof.
  intros F CF Hid A.
  apply functional_extensionality.
  intro x.
  apply Hid.
Qed.

End CoqLoad_0ea5e125a600.
