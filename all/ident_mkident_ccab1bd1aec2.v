(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: ident_case
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ccab1bd1aec2.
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
Theorem ident_case :
  forall (A : Type) (x : ident A) (P : ident A -> Prop),
    (forall a : A, P (mkIdent a)) ->
    P x.
Proof.
  intros A x P H.
  destruct x as [a].
  apply H.
Qed.

End CoqLoad_ccab1bd1aec2.
