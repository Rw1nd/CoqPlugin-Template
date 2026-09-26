(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_rel_symmetric
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5377528e8762.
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
Lemma lift_rel_symmetric :
  forall (A : Type) (R : A -> A -> Prop),
    (forall a b : A, R a b -> R b a) ->
    forall x y : ident A, lift_rel R x y -> lift_rel R y x.
Proof.
  intros A R Hsym x y H.
  unfold lift_rel in *.
  apply Hsym.
  exact H.
Qed.

End CoqLoad_5377528e8762.
