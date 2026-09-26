(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_ext_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7470dacb29ad.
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
Theorem copfmap_ext_function :
  forall (F : Type -> Type) (CPF : CoPFunctor F),
    (forall (A B : Type) (PB : @CoFunP F CPF B) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @copfmap F CPF A B PB f x = @copfmap F CPF A B PB g x) ->
    forall (A B : Type) (PB : @CoFunP F CPF B) (f g : B -> A),
      (forall b : B, f b = g b) ->
      @copfmap F CPF A B PB f = @copfmap F CPF A B PB g.
Proof.
  intros F CPF Hext A B PB f g Hfg.
  apply functional_extensionality.
  intro x.
  eapply Hext.
  - exact Hfg.
Qed.

End CoqLoad_7470dacb29ad.
