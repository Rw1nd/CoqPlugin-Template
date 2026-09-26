(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: duplicate_from_extend_extract_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d6cecc3036a6.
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

Definition duplicate_from_extend {A : Type} : W A -> W (W A) :=
  extend (A:=A) (B:=W A) (@id (W A)).

Theorem duplicate_from_extend_extract :
  forall A : Type,
    compose extract (duplicate_from_extend (A:=A)) = id.
Proof.
  intro A.
  unfold duplicate_from_extend.
  apply comonad_extract_extend.
Qed.


(* Extracted target lemma. *)
Lemma duplicate_from_extend_extract_pointwise :
  forall (A : Type) (w : W A),
    extract (duplicate_from_extend (A:=A) w) = w.
Proof.
  intros A w.
  change (compose extract (duplicate_from_extend (A:=A)) w = id w).
  rewrite (duplicate_from_extend_extract A).
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_d6cecc3036a6.
