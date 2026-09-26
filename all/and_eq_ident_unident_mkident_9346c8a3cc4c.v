(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: ident_isomorphism
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9346c8a3cc4c.
Require Import ExtLib.Structures.Monad.

Inductive ident (A : Type) : Type :=
| mkIdent { unIdent : A }.

Arguments mkIdent {A} _.

(* Some Coq versions don't expose the constructor field as a projection automatically.
   Define it explicitly so the rest of this file is version-stable. *)
Definition unIdent {A : Type} (x : ident A) : A :=
  match x with
  | mkIdent a => a
  end.

Lemma unIdent_mkIdent :
  forall (A : Type) (a : A),
    unIdent (mkIdent a) = a.
Proof.
  reflexivity.
Qed.

Lemma mkIdent_unIdent :
  forall (A : Type) (x : ident A),
    mkIdent (unIdent x) = x.
Proof.
  intros A [a].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem ident_isomorphism :
  forall (A : Type),
    (forall a : A, unIdent (mkIdent a) = a) /\
    (forall x : ident A, mkIdent (unIdent x) = x).
Proof.
  intro A.
  split.
  - apply unIdent_mkIdent.
  - apply mkIdent_unIdent.
Qed.

End CoqLoad_9346c8a3cc4c.
