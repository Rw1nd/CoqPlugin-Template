(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: Same_set_difference_union_distr_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_faaf7a97efbd.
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
Lemma Same_set_difference_union_distr_r :
  forall s s' s'',
    DSet_WF s ->
    DSet_WF s' ->
    DSet_WF s'' ->
    Same_set
      (difference s (union s' s''))
      (intersect (difference s s') (difference s s'')).
Proof.
  intros s s' s'' Hs Hs' Hs'' x.
  rewrite <- (difference_contains s (union s' s'')
             Hs (union_WF s' s'' Hs' Hs'') x).
  rewrite <- (union_contains s' s'' Hs' Hs'' x).
  rewrite <- (intersect_contains (difference s s') (difference s s'')
             (difference_WF s s' Hs Hs')
             (difference_WF s s'' Hs Hs'') x).
  rewrite <- (difference_contains s s' Hs Hs' x).
  rewrite <- (difference_contains s s'' Hs Hs'' x).
  destruct (contains x s), (contains x s'), (contains x s''); reflexivity.
Qed.

End DSetFacts.
End CoqLoad_faaf7a97efbd.
