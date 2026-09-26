(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_15_theories_Structures_CoFunctor.v
   Target lemma: copfmap_comp_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6b283d11e9ea.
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
Theorem copfmap_comp_function :
  forall (F : Type -> Type) (CPF : CoPFunctor F),
    (forall (A B C : Type) (PB : @CoFunP F CPF B) (PC : @CoFunP F CPF C)
            (f : B -> A) (g : C -> B) (x : F A),
        @copfmap F CPF A C PC (fun c => f (g c)) x =
        @copfmap F CPF B C PC g (@copfmap F CPF A B PB f x)) ->
    forall (A B C : Type) (PB : @CoFunP F CPF B) (PC : @CoFunP F CPF C)
           (f : B -> A) (g : C -> B),
      @copfmap F CPF A C PC (fun c => f (g c)) =
      fun x => @copfmap F CPF B C PC g (@copfmap F CPF A B PB f x).
Proof.
  intros F CPF Hcomp A B C PB PC f g.
  apply functional_extensionality.
  intro x.
  apply Hcomp.
Qed.

End CoqLoad_6b283d11e9ea.
