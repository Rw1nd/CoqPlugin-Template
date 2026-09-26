(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: filter_WF_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a2f13781e789.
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
Lemma filter_WF_prop :
  forall s f,
    DSet_WF s ->
    DSet_WF (filter f s).
Proof.
  intros s f Hs.
  apply filter_WF; assumption.
Qed.

End DSetFacts.
End CoqLoad_a2f13781e789.
