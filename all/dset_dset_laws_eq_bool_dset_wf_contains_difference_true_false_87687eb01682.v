(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: difference_contains_elim_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_87687eb01682.
Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Sets.

Lemma andb_true_iff' :
  forall b1 b2 : bool,
    andb b1 b2 = true <-> b1 = true /\ b2 = true.
Proof.
  destruct b1, b2; simpl; split; intro H; intuition congruence.
Qed.

Lemma negb_true_iff_false :
  forall b : bool,
    negb b = true <-> b = false.
Proof.
  destruct b; simpl; split; intro H; intuition congruence.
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

Lemma difference_contains_true_iff :
  forall s s' x,
    DSet_WF s ->
    DSet_WF s' ->
    contains x (difference s s') = true <->
    contains x s = true /\ contains x s' = false.
Proof.
  intros s s' x Hs Hs'.
  rewrite <- (difference_contains s s' Hs Hs' x).
  split.
  - intro H.
    apply (proj1 (andb_true_iff' (contains x s) (negb (contains x s')))) in H.
    destruct H as [H1 H2].
    apply (proj1 (negb_true_iff_false (contains x s'))) in H2.
    split; assumption.
  - intro H.
    destruct H as [H1 H2].
    apply (proj2 (andb_true_iff' (contains x s) (negb (contains x s')))).
    split.
    + exact H1.
    + apply (proj2 (negb_true_iff_false (contains x s'))).
      exact H2.
Qed.


(* Extracted target lemma. *)
Lemma difference_contains_elim_r :
  forall s s' x,
    DSet_WF s ->
    DSet_WF s' ->
    contains x (difference s s') = true ->
    contains x s' = false.
Proof.
  intros s s' x Hs Hs' Hx.
  apply (proj1 (difference_contains_true_iff s s' x Hs Hs')) in Hx.
  exact (proj2 Hx).
Qed.

End DSetFacts.
End CoqLoad_87687eb01682.
