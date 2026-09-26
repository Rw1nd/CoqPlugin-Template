(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extend_extract_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3162c27b2070.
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


(* Extracted target lemma. *)
Lemma comonad_extend_extract_pointwise :
  forall (A : Type) (w : W A),
    extend (A:=A) (B:=A) extract w = w.
Proof.
  intros A w.
  rewrite (comonad_extend_extract A).
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_3162c27b2070.
