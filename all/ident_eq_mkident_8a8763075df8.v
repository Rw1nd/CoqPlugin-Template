(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: payload_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a8763075df8.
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

Lemma mkIdent_injective :
  forall (A : Type) (a b : A),
    mkIdent a = mkIdent b ->
    a = b.
Proof.
  intros A a b H.
  inversion H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma payload_unique :
  forall (A : Type) (x : ident A) (a b : A),
    x = mkIdent a ->
    x = mkIdent b ->
    a = b.
Proof.
  intros A x a b H1 H2.
  rewrite H1 in H2.
  apply mkIdent_injective in H2.
  exact H2.
Qed.

End CoqLoad_8a8763075df8.
