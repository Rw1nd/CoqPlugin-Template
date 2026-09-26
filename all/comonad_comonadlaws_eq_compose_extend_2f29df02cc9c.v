(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extend_extend
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2f29df02cc9c.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.


(* Extracted target lemma. *)
Theorem comonad_extend_extend :
  forall (A B : Type) (f : W B -> A) (g : W A -> B),
    compose (extend (A:=B) (B:=A) f) (extend (A:=A) (B:=B) g) =
    extend (compose f (extend (A:=A) (B:=B) g)).
Proof.
  intros A B f g.
  apply extend_extend.
  assumption.
Qed.

End CoMonadLawFacts.
End CoqLoad_2f29df02cc9c.
