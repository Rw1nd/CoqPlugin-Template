(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: R_pair_changed_left_implies_left_step
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c95ff5c0c7e9.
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

Lemma R_pair_inv :
  forall l r l' r',
    R_pair (l, r) (l', r') ->
    RT l l' \/ (l = l' /\ RU r r').
Proof.
  intros l r l' r' H.
  inversion H; subst.
  - left. assumption.
  - right. split.
    + reflexivity.
    + assumption.
Qed.


(* Extracted target lemma. *)
Lemma R_pair_changed_left_implies_left_step :
  forall l r l' r',
    R_pair (l, r) (l', r') ->
    l <> l' ->
    RT l l'.
Proof.
  intros l r l' r' H Hneq.
  destruct (R_pair_inv l r l' r' H) as [Hrt | [Heq Hru]].
  - exact Hrt.
  - contradiction.
Qed.

End PairRelations.
End CoqLoad_c95ff5c0c7e9.
