(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: contains_add_empty_self
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_46f4340006fc.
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


(* Extracted target lemma. *)
Lemma contains_add_empty_self :
  forall x,
    contains x (add x empty) = true.
Proof.
  intro x.
  exact
    (add_contains (DS := DS) (eqT := eqT) (DSet_Laws := DSL) empty x empty_WF_prop).
Qed.

End DSetFacts.
End CoqLoad_46f4340006fc.
