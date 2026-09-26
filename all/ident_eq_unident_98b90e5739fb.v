(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: ident_eq_of_unIdent_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_98b90e5739fb.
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
Lemma ident_eq_of_unIdent_eq :
  forall (A : Type) (x y : ident A),
    unIdent x = unIdent y ->
    x = y.
Proof.
  intros A [a] [b] H.
  simpl in H.
  subst.
  reflexivity.
Qed.

End CoqLoad_98b90e5739fb.
