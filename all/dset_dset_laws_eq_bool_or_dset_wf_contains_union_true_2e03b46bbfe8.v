(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: union_contains_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2e03b46bbfe8.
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
Lemma union_contains_elim :
  forall s s' x,
    DSet_WF s ->
    DSet_WF s' ->
    contains x (union s s') = true ->
    contains x s = true \/ contains x s' = true.
Proof.
  intros s s' x Hs Hs' Hx.
  apply (proj1 (union_contains_true_iff s s' x Hs Hs')).
  exact Hx.
Qed.

End DSetFacts.
End CoqLoad_2e03b46bbfe8.
