(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: Eqpair_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a902751f7548.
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

Lemma Eqpair_inv :
  forall a c b d, Eqpair (a, c) (b, d) -> rT a b /\ rU c d.
Proof.
  intros a c b d H.
  inversion H; subst.
  split; assumption.
Qed.


(* Extracted target lemma. *)
Lemma Eqpair_sym :
  Symmetric rT ->
  Symmetric rU ->
  Symmetric Eqpair.
Proof.
  intros HsT HsU [a c] [b d] H.
  destruct (Eqpair_inv a c b d H) as [Hab Hcd].
  constructor.
  - apply HsT. exact Hab.
  - apply HsU. exact Hcd.
Qed.

End PairRelations.
End CoqLoad_a902751f7548.
