(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: Included_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f169cfe8f073.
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
Lemma Included_refl :
  forall s, Included s s.
Proof.
  intros s x Hx.
  exact Hx.
Qed.

End DSetFacts.
End CoqLoad_f169cfe8f073.
