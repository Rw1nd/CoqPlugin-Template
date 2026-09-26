(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: ident_has_payload
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_10276c37c2b7.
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
Lemma ident_has_payload :
  forall (A : Type) (x : ident A),
    exists a : A, x = mkIdent a.
Proof.
  intros A [a].
  exists a.
  reflexivity.
Qed.

End CoqLoad_10276c37c2b7.
