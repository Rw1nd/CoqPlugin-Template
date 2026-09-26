(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: remove_contains_self_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6d968a2dd02e.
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
Lemma remove_contains_self_prop :
  forall s x,
    DSet_WF s ->
    contains x (remove x s) = false.
Proof.
  intros s x Hs.
  exact (remove_contains (DS := DS) (eqT := eqT) (DSet_Laws := DSL) s x Hs).
Qed.

End DSetFacts.
End CoqLoad_6d968a2dd02e.
