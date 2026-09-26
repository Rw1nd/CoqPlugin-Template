(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_pred_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_32b93cabf875.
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

Definition lift_pred {A : Type} (P : A -> Prop) (x : ident A) : Prop :=
  P (unIdent x).


(* Extracted target lemma. *)
Theorem lift_pred_decidable :
  forall (A : Type) (P : A -> Prop),
    (forall a : A, {P a} + {~ P a}) ->
    forall x : ident A, {lift_pred P x} + {~ lift_pred P x}.
Proof.
  intros A P H [a].
  simpl.
  apply H.
Qed.

End CoqLoad_32b93cabf875.
