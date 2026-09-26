(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: mkIdent_unIdent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c380b367c62.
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


(* Extracted target lemma. *)
Lemma mkIdent_unIdent :
  forall (A : Type) (x : ident A),
    mkIdent (unIdent x) = x.
Proof.
  intros A [a].
  reflexivity.
Qed.

End CoqLoad_0c380b367c62.
