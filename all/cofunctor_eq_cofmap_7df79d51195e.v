(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_ext_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7df79d51195e.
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
Theorem cofmap_ext_function :
  forall (F : Type -> Type) (CF : CoFunctor F),
    (forall (A B : Type) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @cofmap F CF A B f x = @cofmap F CF A B g x) ->
    forall (A B : Type) (f g : B -> A),
      (forall b : B, f b = g b) ->
      @cofmap F CF A B f = @cofmap F CF A B g.
Proof.
  intros F CF Hext A B f g Hfg.
  apply functional_extensionality.
  intro x.
  eapply Hext.
  exact Hfg.
Qed.

End CoqLoad_7df79d51195e.
