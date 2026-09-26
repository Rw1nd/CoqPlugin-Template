(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: subset_intersect_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33dc66ef8d9d.
Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Sets.

Lemma andb_true_iff' :
  forall b1 b2 : bool,
    andb b1 b2 = true <-> b1 = true /\ b2 = true.
Proof.
  destruct b1, b2; simpl; split; intro H; intuition congruence.
Qed.

Section DSetFacts.

Context {T S : Type}.

Context {eqT : T -> T -> Prop}.

Context {DS : DSet S T}.

Context {DSL : DSet_Laws DS eqT}.

Definition Same_set (s s' : S) : Prop :=
  forall x : T, contains x s = contains x s'.

Definition Included (s s' : S) : Prop :=
  forall x : T, contains x s = true -> contains x s' = true.

Lemma subset_true_iff_Included :
  forall s s',
    DSet_WF s ->
    DSet_WF s' ->
    subset s s' = true <-> Included s s'.
Proof.
  intros s s' Hs Hs'.
  unfold Included.
  exact
    (subset_contains (DS := DS) (eqT := eqT) (DSet_Laws := DSL) s s' Hs Hs').
Qed.

Lemma intersect_contains_true_iff :
  forall s s' x,
    DSet_WF s ->
    DSet_WF s' ->
    contains x (intersect s s') = true <->
    contains x s = true /\ contains x s' = true.
Proof.
  intros s s' x Hs Hs'.
  rewrite <- (intersect_contains s s' Hs Hs' x).
  apply andb_true_iff'.
Qed.


(* Extracted target lemma. *)
Lemma subset_intersect_r :
  forall s s',
    DSet_WF s ->
    DSet_WF s' ->
    subset (intersect s s') s' = true.
Proof.
  intros s s' Hs Hs'.
  apply (proj2
           (subset_true_iff_Included
              (intersect s s') s'
              (intersect_WF s s' Hs Hs') Hs')).
  intros x Hx.
  pose proof (proj1 (intersect_contains_true_iff s s' x Hs Hs') Hx) as Hpair.
  exact (proj2 Hpair).
Qed.

End DSetFacts.
End CoqLoad_33dc66ef8d9d.
