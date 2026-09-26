(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: ident_eq_dec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_96c29ff43981.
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
Theorem ident_eq_dec :
  forall (A : Type),
    (forall x y : A, {x = y} + {x <> y}) ->
    forall x y : ident A, {x = y} + {x <> y}.
Proof.
  intros A Hdec [a] [b].
  destruct (Hdec a b) as [H | H].
  - left.
    subst.
    reflexivity.
  - right.
    intro Heq.
    inversion Heq.
    apply H.
    assumption.
Qed.

End CoqLoad_96c29ff43981.
