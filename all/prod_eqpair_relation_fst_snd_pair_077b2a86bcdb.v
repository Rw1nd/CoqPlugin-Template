(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: Eqpair_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_077b2a86bcdb.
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

End PairRelations.

Section EqpairMap.

Variables T U V W : Type.

Variable rT : relation T.

Variable rU : relation U.

Variable sT : relation V.

Variable sU : relation W.


(* Extracted target lemma. *)
Lemma Eqpair_map :
  forall (f : T -> V) (g : U -> W) p q,
    (forall a b, rT a b -> sT (f a) (f b)) ->
    (forall c d, rU c d -> sU (g c) (g d)) ->
    @Eqpair T U rT rU p q ->
    @Eqpair V W sT sU (f (fst p), g (snd p)) (f (fst q), g (snd q)).
Proof.
  intros f g [a c] [b d] Hf Hg Heq.
  simpl in *.
  inversion Heq; subst.
  constructor.
  - apply Hf. assumption.
  - apply Hg. assumption.
Qed.

End EqpairMap.
End CoqLoad_077b2a86bcdb.
