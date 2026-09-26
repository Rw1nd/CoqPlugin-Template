(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: subset_antisym_Same_set
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d2d3900861c6.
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
Lemma subset_antisym_Same_set :
  forall s s',
    DSet_WF s ->
    DSet_WF s' ->
    subset s s' = true ->
    subset s' s = true ->
    Same_set s s'.
Proof.
  intros s s' Hs Hs' Hsub1 Hsub2 x.
  pose proof (proj1 (subset_true_iff_Included s s' Hs Hs') Hsub1) as Hinc1.
  pose proof (proj1 (subset_true_iff_Included s' s Hs' Hs) Hsub2) as Hinc2.
  destruct (contains x s) eqn:Hx1, (contains x s') eqn:Hx2; try reflexivity.
  - specialize (Hinc1 x Hx1).
    rewrite Hx2 in Hinc1.
    discriminate.
  - specialize (Hinc2 x Hx2).
    rewrite Hx1 in Hinc2.
    discriminate.
Qed.

End DSetFacts.
End CoqLoad_d2d3900861c6.
