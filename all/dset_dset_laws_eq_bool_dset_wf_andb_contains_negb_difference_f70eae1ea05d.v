(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: difference_contains_eq_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f70eae1ea05d.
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
Lemma difference_contains_eq_prop :
  forall s s' x,
    DSet_WF s ->
    DSet_WF s' ->
    andb (contains x s) (negb (contains x s')) = contains x (difference s s').
Proof.
  intros s s' x Hs Hs'.
  exact
    (difference_contains (DS := DS) (eqT := eqT) (DSet_Laws := DSL) s s' Hs Hs' x).
Qed.

End DSetFacts.
End CoqLoad_f70eae1ea05d.
