(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_57_theories_Structures_Traversable.v
   Target lemma: forT_naturality_law
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_04d26dc6e342.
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


(* Extracted target lemma. *)
Theorem forT_naturality_law
  {T} {Tr : Traversable T}
  {F} {ApF : Applicative F}
  {G} {ApG : Applicative G}
  (phi : forall X, F X -> G X)
  (Hnat :
     forall {A B} (f : A -> F B) (x : T A),
       phi _ (mapT (F:=F) f x) =
       mapT (F:=G) (fun a => phi _ (f a)) x) :
  forall {A B} (f : A -> F B) (x : T A),
    phi _ (forT x f) =
    forT (T:=T) (F:=G) x (fun a => phi _ (f a)).
Proof.
  intros A B f x.
  unfold forT.
  apply (@Hnat A B f x).
Qed.

End CoqLoad_04d26dc6e342.
