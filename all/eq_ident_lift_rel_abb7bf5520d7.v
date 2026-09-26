(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_rel_antisymmetric
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_abb7bf5520d7.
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

Lemma ident_eq_of_unIdent_eq :
  forall (A : Type) (x y : ident A),
    unIdent x = unIdent y ->
    x = y.
Proof.
  intros A [a] [b] H.
  simpl in H.
  subst.
  reflexivity.
Qed.

Definition lift_pred {A : Type} (P : A -> Prop) (x : ident A) : Prop :=
  P (unIdent x).

Definition lift_rel {A : Type} (R : A -> A -> Prop) (x y : ident A) : Prop :=
  R (unIdent x) (unIdent y).


(* Extracted target lemma. *)
Lemma lift_rel_antisymmetric :
  forall (A : Type) (R : A -> A -> Prop),
    (forall a b : A, R a b -> R b a -> a = b) ->
    forall x y : ident A,
      lift_rel R x y ->
      lift_rel R y x ->
      x = y.
Proof.
  intros A R Hanti x y Hxy Hyx.
  apply ident_eq_of_unIdent_eq.
  unfold lift_rel in *.
  eapply Hanti; eauto.
Qed.

End CoqLoad_abb7bf5520d7.
