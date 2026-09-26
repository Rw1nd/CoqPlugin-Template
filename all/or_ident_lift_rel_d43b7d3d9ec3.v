(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_rel_total
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d43b7d3d9ec3.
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
Lemma lift_rel_total :
  forall (A : Type) (R : A -> A -> Prop),
    (forall a b : A, R a b \/ R b a) ->
    forall x y : ident A, lift_rel R x y \/ lift_rel R y x.
Proof.
  intros A R Htotal x y.
  unfold lift_rel.
  destruct (Htotal (unIdent x) (unIdent y)) as [H | H].
  - left.
    exact H.
  - right.
    exact H.
Qed.

End CoqLoad_d43b7d3d9ec3.
