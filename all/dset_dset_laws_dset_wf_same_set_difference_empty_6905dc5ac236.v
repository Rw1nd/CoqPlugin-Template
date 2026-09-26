(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: Same_set_difference_empty_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6905dc5ac236.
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
Lemma Same_set_difference_empty_l :
  forall s,
    DSet_WF s ->
    Same_set (difference empty s) empty.
Proof.
  intros s Hs x.
  rewrite <- (difference_contains empty s empty_WF_prop Hs x).
  rewrite (empty_contains_false x).
  destruct (contains x s); reflexivity.
Qed.

End DSetFacts.
End CoqLoad_6905dc5ac236.
