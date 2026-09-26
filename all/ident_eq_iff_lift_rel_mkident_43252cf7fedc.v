(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_rel_respect_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_43252cf7fedc.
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
Lemma lift_rel_respect_eq :
  forall (A : Type) (R : A -> A -> Prop)
         (x y : ident A) (a b : A),
    x = mkIdent a ->
    y = mkIdent b ->
    (lift_rel R x y <-> R a b).
Proof.
  intros A R x y a b Hx Hy.
  subst.
  split; intro H; exact H.
Qed.

End CoqLoad_43252cf7fedc.
