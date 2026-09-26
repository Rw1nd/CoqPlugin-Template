(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: R_pair_not_deterministic_if_left_step
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eaa3fab74f91.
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

Definition R_pair_normal_form (p : T * U) : Prop :=
  forall q, ~ R_pair p q.


(* Extracted target lemma. *)
Lemma R_pair_not_deterministic_if_left_step :
  forall (l l' : T) (r r1 r2 : U),
    RT l l' ->
    r1 <> r2 ->
    ~ deterministic R_pair.
Proof.
  intros l l' r r1 r2 Hrt Hneq Hdet.
  assert (H1 : R_pair (l, r) (l', r1)).
  { apply L. exact Hrt. }
  assert (H2 : R_pair (l, r) (l', r2)).
  { apply L. exact Hrt. }
  specialize (Hdet (l, r) (l', r1) (l', r2) H1 H2).
  assert (r1 = r2) as Heq.
  { inversion Hdet. reflexivity. }
  contradiction.
Qed.

End PairRelations.
End CoqLoad_eaa3fab74f91.
