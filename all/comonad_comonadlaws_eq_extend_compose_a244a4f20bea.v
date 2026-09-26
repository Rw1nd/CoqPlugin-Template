(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extend_extend_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a244a4f20bea.
Require Import Coq.Program.Basics.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.CoMonadLaws.

Section CoMonadLawFacts.

Context {W : Type -> Type}.

Context `{CoMonad W}.

Context `{CoMonadLaws W}.

Theorem comonad_extend_extend :
  forall (A B : Type) (f : W B -> A) (g : W A -> B),
    compose (extend (A:=B) (B:=A) f) (extend (A:=A) (B:=B) g) =
    extend (compose f (extend (A:=A) (B:=B) g)).
Proof.
  intros A B f g.
  apply extend_extend.
  assumption.
Qed.


(* Extracted target lemma. *)
Lemma comonad_extend_extend_pointwise :
  forall (A B : Type) (f : W B -> A) (g : W A -> B) (w : W A),
    extend (A:=B) (B:=A) f (extend (A:=A) (B:=B) g w) =
    extend (compose f (extend (A:=A) (B:=B) g)) w.
Proof.
  intros A B f g w.
  change
    (compose (extend (A:=B) (B:=A) f) (extend (A:=A) (B:=B) g) w =
     extend (compose f (extend (A:=A) (B:=B) g)) w).
  rewrite (comonad_extend_extend A B f g).
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_a244a4f20bea.
