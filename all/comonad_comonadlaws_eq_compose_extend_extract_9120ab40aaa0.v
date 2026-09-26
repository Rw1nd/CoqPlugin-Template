(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extend_extract_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9120ab40aaa0.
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
Theorem comonad_extend_extract_idempotent :
  forall A : Type,
    compose (extend (A:=A) (B:=A) extract) (extend (A:=A) (B:=A) extract) =
    extend (A:=A) (B:=A) extract.
Proof.
  intro A.
  rewrite (comonad_extend_extend A A extract extract).
  rewrite (comonad_extract_extend A A extract).
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_9120ab40aaa0.
