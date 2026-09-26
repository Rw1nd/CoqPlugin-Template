(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extract_extend_extract
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bcfad6c7c005.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.

Theorem comonad_extract_extend :
  forall (A B : Type) (f : W A -> B),
    compose extract (extend (A:=A) (B:=B) f) = f.
Proof.
  intros A B f.
  apply (extract_extend (m:=W) (A:=A) (B:=B) (f:=f)).
Qed.


(* Extracted target lemma. *)
Theorem comonad_extract_extend_extract :
  forall A : Type,
    compose extract (extend (A:=A) (B:=A) extract) = extract.
Proof.
  intro A.
  apply comonad_extract_extend.
Qed.

End CoMonadLawFacts.
End CoqLoad_bcfad6c7c005.
