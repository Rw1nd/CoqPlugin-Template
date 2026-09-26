(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: extract_extend_duplicate_from_extend_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4e01d4b1425b.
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

Theorem extract_extend_duplicate_from_extend :
  forall A : Type,
    compose extract
      (extend (A:=A) (B:=W (W A)) (duplicate_from_extend (A:=A))) =
    duplicate_from_extend (A:=A).
Proof.
  intro A.
  apply comonad_extract_extend.
Qed.


(* Extracted target lemma. *)
Lemma extract_extend_duplicate_from_extend_pointwise :
  forall (A : Type) (w : W A),
    extract
      (extend (A:=A) (B:=W (W A)) (duplicate_from_extend (A:=A)) w) =
    duplicate_from_extend (A:=A) w.
Proof.
  intros A w.
  change
    (compose extract
       (extend (A:=A) (B:=W (W A)) (duplicate_from_extend (A:=A))) w =
     duplicate_from_extend (A:=A) w).
  rewrite (extract_extend_duplicate_from_extend A).
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_4e01d4b1425b.
