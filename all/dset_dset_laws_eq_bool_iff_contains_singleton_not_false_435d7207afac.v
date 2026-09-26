(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: singleton_contains_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_435d7207afac.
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

Lemma singleton_not_contains_neq :
  forall t u,
    ~ eqT t u ->
    contains t (singleton u) = false.
Proof.
  intros t u Hneq.
  destruct (contains t (singleton u)) eqn:Hc.
  - exfalso.
    apply Hneq.
    apply (proj1 (singleton_contains t u)).
    exact Hc.
  - reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma singleton_contains_false_iff :
  forall t u,
    contains t (singleton u) = false <-> ~ eqT t u.
Proof.
  intros t u.
  split.
  - intro Hc.
    intro Heq.
    apply (proj2 (singleton_contains t u)) in Heq.
    rewrite Hc in Heq.
    discriminate.
  - apply singleton_not_contains_neq.
Qed.

End DSetFacts.
End CoqLoad_435d7207afac.
