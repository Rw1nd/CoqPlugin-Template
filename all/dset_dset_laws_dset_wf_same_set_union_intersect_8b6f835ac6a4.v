(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: Same_set_union_distrib_intersect
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8b6f835ac6a4.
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
Lemma Same_set_union_distrib_intersect :
  forall s s' s'',
    DSet_WF s ->
    DSet_WF s' ->
    DSet_WF s'' ->
    Same_set
      (union s (intersect s' s''))
      (intersect (union s s') (union s s'')).
Proof.
  intros s s' s'' Hs Hs' Hs'' x.
  rewrite <- (union_contains s (intersect s' s'') Hs (intersect_WF s' s'' Hs' Hs'') x).
  rewrite <- (intersect_contains s' s'' Hs' Hs'' x).
  rewrite <- (intersect_contains (union s s') (union s s'')
             (union_WF s s' Hs Hs') (union_WF s s'' Hs Hs'') x).
  rewrite <- (union_contains s s' Hs Hs' x).
  rewrite <- (union_contains s s'' Hs Hs'' x).
  destruct (contains x s), (contains x s'), (contains x s''); reflexivity.
Qed.

End DSetFacts.
End CoqLoad_8b6f835ac6a4.
