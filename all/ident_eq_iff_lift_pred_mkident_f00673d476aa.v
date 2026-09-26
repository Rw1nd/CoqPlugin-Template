(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_pred_respect_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f00673d476aa.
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
Lemma lift_pred_respect_eq :
  forall (A : Type) (P : A -> Prop) (x : ident A) (a : A),
    x = mkIdent a ->
    (lift_pred P x <-> P a).
Proof.
  intros A P x a H.
  subst.
  split; intro H0; exact H0.
Qed.

End CoqLoad_f00673d476aa.
