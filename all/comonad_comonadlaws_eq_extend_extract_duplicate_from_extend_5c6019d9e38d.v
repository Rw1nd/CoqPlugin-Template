(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: duplicate_from_extend_extend_extract_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5c6019d9e38d.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.

Theorem comonad_extend_extract :
  forall A : Type,
    extend (B:=A) extract = id.
Proof.
  intros A.
  apply extend_extract.
  - assumption.
  - exact A.
Qed.

Lemma comonad_extend_extract_pointwise :
  forall (A : Type) (w : W A),
    extend (A:=A) (B:=A) extract w = w.
Proof.
  intros A w.
  rewrite (comonad_extend_extract A).
  reflexivity.
Qed.

Definition duplicate_from_extend {A : Type} : W A -> W (W A) :=
  extend (A:=A) (B:=W A) (@id (W A)).


(* Extracted target lemma. *)
Lemma duplicate_from_extend_extend_extract_pointwise :
  forall (A : Type) (w : W A),
    extend (A:=W A) (B:=W A) extract (duplicate_from_extend (A:=A) w) =
    duplicate_from_extend (A:=A) w.
Proof.
  intros A w.
  apply (comonad_extend_extract_pointwise (W A) (duplicate_from_extend (A:=A) w)).
Qed.

End CoMonadLawFacts.
End CoqLoad_5c6019d9e38d.
