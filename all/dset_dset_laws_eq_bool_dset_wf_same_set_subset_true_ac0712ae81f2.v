(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: Same_set_subset
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac0712ae81f2.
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
Lemma Same_set_subset :
  forall s s',
    DSet_WF s ->
    DSet_WF s' ->
    Same_set s s' ->
    subset s s' = true.
Proof.
  intros s s' Hs Hs' Hsame.
  apply (proj2 (subset_true_iff_Included s s' Hs Hs')).
  intros x Hx.
  rewrite <- (Hsame x).
  exact Hx.
Qed.

End DSetFacts.
End CoqLoad_ac0712ae81f2.
