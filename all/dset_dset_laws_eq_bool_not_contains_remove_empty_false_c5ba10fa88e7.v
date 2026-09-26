(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: contains_remove_other_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c5ba10fa88e7.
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


(* Extracted target lemma. *)
Lemma contains_remove_other_empty :
  forall x y,
    ~ eqT x y ->
    contains x (remove y empty) = false.
Proof.
  intros x y Hneq.
  rewrite
    (remove_contains_not (DS := DS) (eqT := eqT) (DSet_Laws := DSL) empty
                          empty_WF_prop Hneq).
  rewrite (empty_contains_false x).
  reflexivity.
Qed.

End DSetFacts.
End CoqLoad_c5ba10fa88e7.
