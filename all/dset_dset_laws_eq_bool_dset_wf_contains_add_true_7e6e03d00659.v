(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: add_contains_self_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7e6e03d00659.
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
Lemma add_contains_self_prop :
  forall s x,
    DSet_WF s ->
    contains x (add x s) = true.
Proof.
  intros s x Hs.
  exact (add_contains (DS := DS) (eqT := eqT) (DSet_Laws := DSL) s x Hs).
Qed.

End DSetFacts.
End CoqLoad_7e6e03d00659.
