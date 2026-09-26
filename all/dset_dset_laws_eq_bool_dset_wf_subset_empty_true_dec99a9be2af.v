(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: subset_empty_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dec99a9be2af.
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

Lemma empty_WF_prop :
  DSet_WF empty.
Proof.
  exact (empty_WF (DS := DS) (eqT := eqT) (DSet_Laws := DSL)).
Qed.

Lemma empty_contains_false :
  forall x, contains x empty = false.
Proof.
  intro x.
  exact (empty_not_contains (DS := DS) (eqT := eqT) (DSet_Laws := DSL) x).
Qed.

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
Lemma subset_empty_l :
  forall s,
    DSet_WF s ->
    subset empty s = true.
Proof.
  intros s Hs.
  apply (proj2 (subset_true_iff_Included empty s empty_WF_prop Hs)).
  intros x Hx.
  rewrite (empty_contains_false x) in Hx.
  discriminate.
Qed.

End DSetFacts.
End CoqLoad_dec99a9be2af.
