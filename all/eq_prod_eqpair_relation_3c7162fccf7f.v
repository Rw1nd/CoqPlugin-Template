(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: Eqpair_antisymmetric
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c7162fccf7f.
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
Lemma Eqpair_antisymmetric :
  (forall a b, rT a b -> rT b a -> a = b) ->
  (forall c d, rU c d -> rU d c -> c = d) ->
  forall p q, Eqpair p q -> Eqpair q p -> p = q.
Proof.
  intros HT HU [a c] [b d] Hab Hba.
  destruct (Eqpair_inv a c b d Hab) as [HabT HabU].
  destruct (Eqpair_inv b d a c Hba) as [HbaT HbaU].
  assert (a = b) as HabEq.
  { eapply HT; eauto. }
  assert (c = d) as HcdEq.
  { eapply HU; eauto. }
  subst. reflexivity.
Qed.

End PairRelations.
End CoqLoad_3c7162fccf7f.
