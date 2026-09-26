(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: Same_set_intersect_subset_absorb
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0bbacc5d3083.
Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Sets.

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


(* Extracted target lemma. *)
Lemma Same_set_intersect_subset_absorb :
  forall s s',
    DSet_WF s ->
    DSet_WF s' ->
    subset s s' = true ->
    Same_set (intersect s s') s.
Proof.
  intros s s' Hs Hs' Hsub x.
  pose proof (proj1 (subset_true_iff_Included s s' Hs Hs') Hsub) as Hinc.
  rewrite <- (intersect_contains s s' Hs Hs' x).
  destruct (contains x s) eqn:Hx1, (contains x s') eqn:Hx2; try reflexivity.
  specialize (Hinc x Hx1).
  rewrite Hx2 in Hinc.
  discriminate.
Qed.

End DSetFacts.
End CoqLoad_0bbacc5d3083.
