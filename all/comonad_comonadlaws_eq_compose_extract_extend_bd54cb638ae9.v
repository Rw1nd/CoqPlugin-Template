(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extract_extend
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bd54cb638ae9.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.


(* Extracted target lemma. *)
Theorem comonad_extract_extend :
  forall (A B : Type) (f : W A -> B),
    compose extract (extend (A:=A) (B:=B) f) = f.
Proof.
  intros A B f.
  apply (extract_extend (m:=W) (A:=A) (B:=B) (f:=f)).
Qed.

End CoMonadLawFacts.
End CoqLoad_bd54cb638ae9.
