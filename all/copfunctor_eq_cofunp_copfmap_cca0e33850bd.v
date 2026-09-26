(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cca0e33850bd.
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
Theorem copfmap_ext :
  forall (F : Type -> Type) (CPF : CoPFunctor F),
    (forall (A B : Type) (PB : @CoFunP F CPF B) (f g : B -> A),
        (forall b : B, f b = g b) ->
        forall x : F A, @copfmap F CPF A B PB f x = @copfmap F CPF A B PB g x) ->
    forall (A B : Type) (PB : @CoFunP F CPF B) (f g : B -> A),
      (forall b : B, f b = g b) ->
      forall x : F A, @copfmap F CPF A B PB f x = @copfmap F CPF A B PB g x.
Proof.
  intros F CPF H A B PB f g Hfg x.
  eapply H.
  - exact Hfg.
Qed.

End CoqLoad_cca0e33850bd.
