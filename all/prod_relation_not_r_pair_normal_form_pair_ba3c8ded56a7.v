(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: R_pair_normal_form_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ba3c8ded56a7.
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

Definition R_pair_normal_form (p : T * U) : Prop :=
  forall q, ~ R_pair p q.


(* Extracted target lemma. *)
Lemma R_pair_normal_form_intro :
  forall l r,
    (forall l', ~ RT l l') ->
    (forall r', ~ RU r r') ->
    R_pair_normal_form (l, r).
Proof.
  intros l r Hleft Hright [l' r'] Hstep.
  destruct (R_pair_inv l r l' r' Hstep) as [Hrt | [Heq Hru]].
  - apply (Hleft l'). exact Hrt.
  - apply (Hright r'). exact Hru.
Qed.

End PairRelations.
End CoqLoad_ba3c8ded56a7.
