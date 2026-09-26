(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_85_theories_Structures_CoMonadLaws.v
   Target lemma: comonad_extend_extract_idempotent_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2f6214f77bef.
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


(* Extracted target lemma. *)
Lemma comonad_extend_extract_idempotent_pointwise :
  forall (A : Type) (w : W A),
    extend (A:=A) (B:=A) extract (extend (A:=A) (B:=A) extract w) =
    extend (A:=A) (B:=A) extract w.
Proof.
  intros A w.
  change
    (compose (extend (A:=A) (B:=A) extract)
             (extend (A:=A) (B:=A) extract) w =
     extend (A:=A) (B:=A) extract w).
  rewrite (comonad_extend_extract_idempotent A).
  reflexivity.
Qed.

End CoMonadLawFacts.
End CoqLoad_2f6214f77bef.
