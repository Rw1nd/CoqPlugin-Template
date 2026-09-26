(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extract_extend_extract_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ecc9d34b7f71.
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
Lemma comonad_extract_extend_extract_pointwise :
  forall (A : Type) (w : W A),
    extract (extend (A:=A) (B:=A) extract w) = extract w.
Proof.
  intros A w.
  apply (comonad_extract_extend_pointwise A A extract w).
Qed.

End CoMonadLawFacts.
End CoqLoad_ecc9d34b7f71.
