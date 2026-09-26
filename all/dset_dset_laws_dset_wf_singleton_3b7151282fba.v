(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: singleton_WF_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b7151282fba.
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
Lemma singleton_WF_prop :
  forall x, DSet_WF (singleton x).
Proof.
  intro x.
  apply singleton_WF.
Qed.

End DSetFacts.
End CoqLoad_3b7151282fba.
