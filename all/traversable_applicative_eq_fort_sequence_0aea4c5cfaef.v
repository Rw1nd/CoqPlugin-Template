(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_57_theories_Structures_Traversable.v
   Target lemma: sequence_naturality_law_from_forT
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0aea4c5cfaef.
Require Import ExtLib.Structures.Applicative.

Require Import Coq.Logic.FunctionalExtensionality.

Set Universe Polymorphism.

Class Traversable@{d r} (T : Type@{d} -> Type@{r}) : Type :=
{
  mapT :
    forall {F : Type@{d} -> Type@{r}} {Ap : Applicative@{d r} F}
      {A B : Type@{d}},
      (A -> F B) -> T A -> F (T B)
}.

Definition forT@{d r} {T : Type@{d} -> Type@{r}} {Tr : Traversable T}
  {F : Type@{d} -> Type@{r}} {Ap : Applicative F}
  {A B : Type@{d}} (aT : T A) (f : A -> F B) : F (T B) :=
  mapT f aT.

Definition sequence@{d r} {T : Type@{d} -> Type@{r}}
  {Tr : Traversable T} {F : Type@{d} -> Type@{r}}
  {Ap : Applicative F} {A : Type@{d}} : T (F A) -> F (T A) :=
  mapT (@id (F A)).

Lemma sequence_as_forT
  {T} {Tr : Traversable T}
  {F} {Ap : Applicative F}
  {A} (x : T (F A)) :
  sequence x = forT x (@id (F A)).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem sequence_naturality_law_from_forT
  {T} {Tr : Traversable T}
  {F} {ApF : Applicative F}
  {G} {ApG : Applicative G}
  (phi : forall X, F X -> G X)
  (Hnat :
     forall {A B} (f : A -> F B) (x : T A),
       phi _ (forT x f) =
       forT (T:=T) (F:=G) x (fun a => phi _ (f a))) :
  forall {X} (x : T (F X)),
    phi _ (sequence (T:=T) (F:=F) x) =
    forT (T:=T) (F:=G) x (fun y => phi _ y).
Proof.
  intros X x.
  rewrite sequence_as_forT.
  apply (@Hnat (F X) X (@id (F X)) x).
Qed.

End CoqLoad_0aea4c5cfaef.
