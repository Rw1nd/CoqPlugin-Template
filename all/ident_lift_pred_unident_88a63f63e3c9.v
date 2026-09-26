(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_pred_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_88a63f63e3c9.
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
Lemma lift_pred_elim :
  forall (A : Type) (P : A -> Prop) (x : ident A),
    lift_pred P x ->
    P (unIdent x).
Proof.
  intros A P x H.
  exact H.
Qed.

End CoqLoad_88a63f63e3c9.
