(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: mkIdent_surjective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1f3e5d27e80b.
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
Lemma mkIdent_surjective :
  forall (A : Type) (x : ident A),
    exists a : A, mkIdent a = x.
Proof.
  intros A [a].
  exists a.
  reflexivity.
Qed.

End CoqLoad_1f3e5d27e80b.
