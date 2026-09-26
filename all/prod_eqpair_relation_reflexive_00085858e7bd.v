(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: Eqpair_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_00085858e7bd.
Require Import Coq.Relations.Relation_Definitions.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Tactics.Injection.

Require Import Coq.Relations.Relation_Operators.

Definition deterministic {A : Type} (Rel : relation A) : Prop :=
  forall x y z, Rel x y -> Rel x z -> y = z.

Section PairRelations.

Variables T U : Type.

Variable RT : relation T.

Variable RU : relation U.

Variable rT : relation T.

Variable rU : relation U.

Inductive R_pair : T * U -> T * U -> Prop :=
  | L : forall l l' r r', RT l l' -> R_pair (l, r) (l', r')
  | R : forall l r r', RU r r' -> R_pair (l, r) (l, r').

Inductive Eqpair : relation (T * U) :=
  | Eqpair_both : forall a b c d, rT a b -> rU c d -> Eqpair (a, c) (b, d).


(* Extracted target lemma. *)
Lemma Eqpair_refl :
  Reflexive rT ->
  Reflexive rU ->
  Reflexive Eqpair.
Proof.
  intros HrT HrU [a c].
  constructor.
  - apply HrT.
  - apply HrU.
Qed.

End PairRelations.
End CoqLoad_00085858e7bd.
