(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: extract_respects_argument_equality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_037c742b4c6b.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.


(* Extracted target lemma. *)
Lemma extract_respects_argument_equality :
  forall (A : Type) (w1 w2 : W A),
    w1 = w2 ->
    extract w1 = extract w2.
Proof.
  intros A w1 w2 Hw.
  subst.
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_037c742b4c6b.
