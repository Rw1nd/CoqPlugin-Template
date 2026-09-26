(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: Included_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_62573be5d35f.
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
Lemma Included_trans :
  forall s s' s'', Included s s' -> Included s' s'' -> Included s s''.
Proof.
  intros s s' s'' H1 H2 x Hx.
  apply H2.
  apply H1.
  exact Hx.
Qed.

End DSetFacts.
End CoqLoad_62573be5d35f.
