(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: extend_respects_function_equality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_116a65d881fc.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.


(* Extracted target lemma. *)
Lemma extend_respects_function_equality :
  forall (A B : Type) (f g : W A -> B),
    f = g ->
    forall w : W A,
      extend (A:=A) (B:=B) f w = extend (A:=A) (B:=B) g w.
Proof.
  intros A B f g Hfg w.
  subst.
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_116a65d881fc.
