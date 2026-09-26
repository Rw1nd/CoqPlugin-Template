(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: subset_union_mono_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db40a7d934cd.
Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Sets.

Lemma orb_true_iff' :
  forall b1 b2 : bool,
    orb b1 b2 = true <-> b1 = true \/ b2 = true.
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

Lemma union_contains_true_iff :
  forall s s' x,
    DSet_WF s ->
    DSet_WF s' ->
    contains x (union s s') = true <->
    contains x s = true \/ contains x s' = true.
Proof.
  intros s s' x Hs Hs'.
  rewrite <- (union_contains s s' Hs Hs' x).
  apply orb_true_iff'.
Qed.


(* Extracted target lemma. *)
Lemma subset_union_mono_l :
  forall s s' s'',
    DSet_WF s ->
    DSet_WF s' ->
    DSet_WF s'' ->
    subset s s' = true ->
    subset (union s s'') (union s' s'') = true.
Proof.
  intros s s' s'' Hs Hs' Hs'' Hsub.
  pose proof (proj1 (subset_true_iff_Included s s' Hs Hs') Hsub) as Hinc.
  apply (proj2
           (subset_true_iff_Included
              (union s s'') (union s' s'')
              (union_WF s s'' Hs Hs'')
              (union_WF s' s'' Hs' Hs''))).
  intros x Hx.
  apply (proj1 (union_contains_true_iff s s'' x Hs Hs'')) in Hx.
  apply (proj2 (union_contains_true_iff s' s'' x Hs' Hs'')).
  destruct Hx as [Hx | Hx].
  - left.
    apply Hinc.
    exact Hx.
  - right.
    exact Hx.
Qed.

End DSetFacts.
End CoqLoad_db40a7d934cd.
