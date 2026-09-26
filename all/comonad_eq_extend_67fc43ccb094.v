(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: extend_respects_argument_equality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67fc43ccb094.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.


(* Extracted target lemma. *)
Lemma extend_respects_argument_equality :
  forall (A B : Type) (f : W A -> B) (w1 w2 : W A),
    w1 = w2 ->
    extend (A:=A) (B:=B) f w1 = extend (A:=A) (B:=B) f w2.
Proof.
  intros A B f w1 w2 Hw.
  subst.
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_67fc43ccb094.
