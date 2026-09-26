(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: empty_contains_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f7ac8b7f8f29.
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
Lemma empty_contains_false :
  forall x, contains x empty = false.
Proof.
  intro x.
  exact (empty_not_contains (DS := DS) (eqT := eqT) (DSet_Laws := DSL) x).
Qed.

End DSetFacts.
End CoqLoad_f7ac8b7f8f29.
