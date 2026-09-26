(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: unIdent_congr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2eb2869e8cf7.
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
Lemma unIdent_congr :
  forall (A : Type) (x y : ident A),
    x = y ->
    unIdent x = unIdent y.
Proof.
  intros A x y H.
  subst.
  reflexivity.
Qed.

End CoqLoad_2eb2869e8cf7.
