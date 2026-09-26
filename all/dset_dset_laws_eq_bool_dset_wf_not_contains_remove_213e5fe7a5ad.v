(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: remove_contains_other_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_213e5fe7a5ad.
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
Lemma remove_contains_other_prop :
  forall s x y,
    DSet_WF s ->
    ~ eqT x y ->
    contains x (remove y s) = contains x s.
Proof.
  intros s x y Hs Hneq.
  exact
    (remove_contains_not (DS := DS) (eqT := eqT) (DSet_Laws := DSL) s Hs Hneq).
Qed.

End DSetFacts.
End CoqLoad_213e5fe7a5ad.
