(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extend_extract
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2f0795058def.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.


(* Extracted target lemma. *)
Theorem comonad_extend_extract :
  forall A : Type,
    extend (B:=A) extract = id.
Proof.
  intros A.
  apply extend_extract.
  - assumption.
  - exact A.
Qed.

End CoMonadLawFacts.
End CoqLoad_2f0795058def.
