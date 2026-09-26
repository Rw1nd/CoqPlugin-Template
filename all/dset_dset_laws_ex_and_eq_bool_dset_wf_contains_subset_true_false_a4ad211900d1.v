(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: subset_false_of_counterexample
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4ad211900d1.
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
Lemma subset_false_of_counterexample :
  forall s s',
    DSet_WF s ->
    DSet_WF s' ->
    (exists x, contains x s = true /\ contains x s' = false) ->
    subset s s' = false.
Proof.
  intros s s' Hs Hs' [x [Hx1 Hx2]].
  destruct (subset s s') eqn:Hsub.
  - pose proof (proj1 (subset_true_iff_Included s s' Hs Hs') Hsub) as Hinc.
    specialize (Hinc x Hx1).
    rewrite Hx2 in Hinc.
    discriminate.
  - reflexivity.
Qed.

End DSetFacts.
End CoqLoad_a4ad211900d1.
