(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_respect_fun_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7734fb0cd523.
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
Theorem cofmap_respect_fun_eq :
  forall (F : Type -> Type) (CF : CoFunctor F)
         (A B : Type) (f g : B -> A) (x : F A),
    f = g ->
    @cofmap F CF A B f x = @cofmap F CF A B g x.
Proof.
  intros F CF A B f g x H.
  subst g.
  reflexivity.
Qed.

End CoqLoad_7734fb0cd523.
