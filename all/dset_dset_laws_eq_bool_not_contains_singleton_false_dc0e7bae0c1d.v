(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: singleton_not_contains_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dc0e7bae0c1d.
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


(* Extracted target lemma. *)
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

End DSetFacts.
End CoqLoad_dc0e7bae0c1d.
