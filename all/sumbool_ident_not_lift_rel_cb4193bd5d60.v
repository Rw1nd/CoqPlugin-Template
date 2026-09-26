(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_rel_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cb4193bd5d60.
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

Definition lift_rel {A : Type} (R : A -> A -> Prop) (x y : ident A) : Prop :=
  R (unIdent x) (unIdent y).


(* Extracted target lemma. *)
Theorem lift_rel_decidable :
  forall (A : Type) (R : A -> A -> Prop),
    (forall a b : A, {R a b} + {~ R a b}) ->
    forall x y : ident A, {lift_rel R x y} + {~ lift_rel R x y}.
Proof.
  intros A R H [a] [b].
  simpl.
  apply H.
Qed.

End CoqLoad_cb4193bd5d60.
