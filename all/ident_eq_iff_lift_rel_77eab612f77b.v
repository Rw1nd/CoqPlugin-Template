(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_rel_eq_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_77eab612f77b.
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


(* Extracted target lemma. *)
Lemma lift_rel_eq_iff :
  forall (A : Type) (x y : ident A),
    lift_rel (@eq A) x y <-> x = y.
Proof.
  intros A x y.
  split.
  - apply ident_eq_of_unIdent_eq.
  - apply unIdent_eq_of_ident_eq.
Qed.

End CoqLoad_77eab612f77b.
