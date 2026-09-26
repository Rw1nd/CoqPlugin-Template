(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_respect_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8bb5a8d80776.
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
Theorem cofmap_respect_eq :
  forall (F : Type -> Type) (CF : CoFunctor F)
         (A B : Type) (f : B -> A) (x y : F A),
    x = y ->
    @cofmap F CF A B f x = @cofmap F CF A B f y.
Proof.
  intros F CF A B f x y H.
  subst y.
  reflexivity.
Qed.

End CoqLoad_8bb5a8d80776.
