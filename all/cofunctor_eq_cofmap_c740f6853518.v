(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: cofmap_comp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c740f6853518.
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
Theorem cofmap_comp :
  forall (F : Type -> Type) (CF : CoFunctor F),
    (forall (A B C : Type) (f : B -> A) (g : C -> B) (x : F A),
        @cofmap F CF A C (fun c => f (g c)) x =
        @cofmap F CF B C g (@cofmap F CF A B f x)) ->
    forall (A B C : Type) (f : B -> A) (g : C -> B) (x : F A),
      @cofmap F CF A C (fun c => f (g c)) x =
      @cofmap F CF B C g (@cofmap F CF A B f x).
Proof.
  intros F CF H A B C f g x.
  apply H.
Qed.

End CoqLoad_c740f6853518.
