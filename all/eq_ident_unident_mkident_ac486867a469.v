(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: unIdent_mkIdent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac486867a469.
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
Lemma unIdent_mkIdent :
  forall (A : Type) (a : A),
    unIdent (mkIdent a) = a.
Proof.
  reflexivity.
Qed.

End CoqLoad_ac486867a469.
