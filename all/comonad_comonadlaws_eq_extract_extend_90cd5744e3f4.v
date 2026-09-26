(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extract_after_nested_extend_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_90cd5744e3f4.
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

Lemma comonad_extract_extend_pointwise :
  forall (A B : Type) (f : W A -> B) (w : W A),
    extract (extend (A:=A) (B:=B) f w) = f w.
Proof.
  intros A B f w.
  change (compose extract (extend (A:=A) (B:=B) f) w = f w).
  rewrite (comonad_extract_extend A B f).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma comonad_extract_after_nested_extend_pointwise :
  forall (A B : Type) (f : W B -> A) (g : W A -> B) (w : W A),
    extract (extend (A:=B) (B:=A) f (extend (A:=A) (B:=B) g w)) =
    f (extend (A:=A) (B:=B) g w).
Proof.
  intros A B f g w.
  apply (comonad_extract_extend_pointwise
           B A f (extend (A:=A) (B:=B) g w)).
Qed.

End CoMonadLawFacts.
End CoqLoad_90cd5744e3f4.
