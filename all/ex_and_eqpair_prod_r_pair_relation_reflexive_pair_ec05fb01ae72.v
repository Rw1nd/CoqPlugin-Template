(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: R_pair_Eqpair_simulation
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ec05fb01ae72.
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
Lemma R_pair_Eqpair_simulation :
  Reflexive rU ->
  (forall a b a', rT a b -> RT a a' -> exists b', RT b b' /\ rT a' b') ->
  (forall c d c', rU c d -> RU c c' -> exists d', RU d d' /\ rU c' d') ->
  forall a c b d a' c',
    Eqpair (a, c) (b, d) ->
    R_pair (a, c) (a', c') ->
    exists b' d',
      R_pair (b, d) (b', d') /\ Eqpair (a', c') (b', d').
Proof.
  intros HrU HsimT HsimU a c b d a' c' Heq Hstep.
  destruct (Eqpair_inv a c b d Heq) as [Hab Hcd].
  destruct (R_pair_inv a c a' c' Hstep) as [Hleft | [Heqleft Hright]].
  - destruct (HsimT a b a' Hab Hleft) as [b' [Hb' HrTb']].
    exists b'. exists c'.
    split.
    + apply L. exact Hb'.
    + constructor.
      * exact HrTb'.
      * apply HrU.
  - subst a'.
    destruct (HsimU c d c' Hcd Hright) as [d' [Hd' HrUd']].
    exists b. exists d'.
    split.
    + apply R. exact Hd'.
    + constructor.
      * exact Hab.
      * exact HrUd'.
Qed.

End PairRelations.
End CoqLoad_ec05fb01ae72.
