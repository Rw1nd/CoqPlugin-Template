(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: subset_difference_antimono_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fd51fa924c38.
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
Lemma subset_difference_antimono_r :
  forall s s' s'',
    DSet_WF s ->
    DSet_WF s' ->
    DSet_WF s'' ->
    subset s' s'' = true ->
    subset (difference s s'') (difference s s') = true.
Proof.
  intros s s' s'' Hs Hs' Hs'' Hsub.
  pose proof (proj1 (subset_true_iff_Included s' s'' Hs' Hs'') Hsub) as Hinc.
  apply (proj2
           (subset_true_iff_Included
              (difference s s'') (difference s s')
              (difference_WF s s'' Hs Hs'')
              (difference_WF s s' Hs Hs'))).
  intros x Hx.
  apply (proj1 (difference_contains_true_iff s s'' x Hs Hs'')) in Hx.
  destruct Hx as [Hx1 Hx2].
  apply (proj2 (difference_contains_true_iff s s' x Hs Hs')).
  split.
  - exact Hx1.
  - destruct (contains x s') eqn:Hx'.
    + specialize (Hinc x Hx').
      rewrite Hx2 in Hinc.
      discriminate.
    + reflexivity.
Qed.

End DSetFacts.
End CoqLoad_fd51fa924c38.
