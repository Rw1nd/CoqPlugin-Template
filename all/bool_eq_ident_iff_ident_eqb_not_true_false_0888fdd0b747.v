(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: ident_eqb_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0888fdd0b747.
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

Lemma unIdent_eq_of_ident_eq :
  forall (A : Type) (x y : ident A),
    x = y ->
    unIdent x = unIdent y.
Proof.
  intros A x y H.
  subst.
  reflexivity.
Qed.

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

Definition ident_eqb {A : Type} (eqb : A -> A -> bool) (x y : ident A) : bool :=
  eqb (unIdent x) (unIdent y).

Lemma ident_eqb_true_iff :
  forall (A : Type) (eqb : A -> A -> bool),
    (forall a b : A, eqb a b = true <-> a = b) ->
    forall x y : ident A, ident_eqb eqb x y = true <-> x = y.
Proof.
  intros A eqb Heqb x y.
  split.
  - intro H.
    apply ident_eq_of_unIdent_eq.
    apply (proj1 (Heqb (unIdent x) (unIdent y))).
    exact H.
  - intro H.
    apply (proj2 (Heqb (unIdent x) (unIdent y))).
    apply unIdent_eq_of_ident_eq.
    exact H.
Qed.


(* Extracted target lemma. *)
Lemma ident_eqb_false_iff :
  forall (A : Type) (eqb : A -> A -> bool),
    (forall a b : A, eqb a b = true <-> a = b) ->
    forall x y : ident A, ident_eqb eqb x y = false <-> x <> y.
Proof.
  intros A eqb Heqb x y.
  split.
  - intro Hfalse.
    intro Heqxy.
    pose proof (proj2 (ident_eqb_true_iff A eqb Heqb x y) Heqxy) as Htrue.
    rewrite Hfalse in Htrue.
    discriminate.
  - intro Hneq.
    destruct (ident_eqb eqb x y) eqn:Heqxy.
    + exfalso.
      apply Hneq.
      apply (proj1 (ident_eqb_true_iff A eqb Heqb x y)).
      exact Heqxy.
    + reflexivity.
Qed.

End CoqLoad_0888fdd0b747.
