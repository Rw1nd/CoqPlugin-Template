(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_pred_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6b830f4ec88.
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
Lemma lift_pred_intro :
  forall (A : Type) (P : A -> Prop) (a : A),
    P a ->
    lift_pred P (mkIdent a).
Proof.
  intros A P a H.
  exact H.
Qed.

End CoqLoad_b6b830f4ec88.
