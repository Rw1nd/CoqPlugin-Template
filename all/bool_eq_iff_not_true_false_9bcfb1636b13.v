(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_49_theories_Data_Graph_GraphAdjList.v
   Target lemma: eq_dec_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9bcfb1636b13.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Data.List.

Require Import ExtLib.Data.PPair.

Require Import ExtLib.Data.Monads.WriterMonad.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import ExtLib.Data.Graph.Graph.

Require Import ExtLib.Data.Graph.BuildGraph.

Require Import ExtLib.Data.Graph.GraphAdjList.

Require Import Coq.Lists.List.

Require Import Coq.Bool.Bool.

Section ListInDecFacts.

Context {V : Type}.

Context {eq_dec : V -> V -> bool}.

Hypothesis eq_dec_ok :
  forall x y : V, eq_dec x y = true <-> x = y.

Local Instance rel_dec_of_eq_dec2 : RelDec (@eq V) :=
  {| rel_dec := eq_dec |}.

Lemma eq_dec_refl :
  forall x : V, eq_dec x x = true.
Proof.
  intro x.
  apply (proj2 (eq_dec_ok x x)).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma eq_dec_false_iff :
  forall x y : V, eq_dec x y = false <-> x <> y.
Proof.
  intros x y.
  destruct (eq_dec x y) eqn:E.
  - split.
    + discriminate.
    + intro Hneq.
      exfalso.
      apply Hneq.
      apply (proj1 (eq_dec_ok x y)).
      exact E.
  - split.
    + intro Hfalse.
      intro Heq.
      subst.
      rewrite eq_dec_refl in E.
      discriminate.
    + intro Hneq.
      reflexivity.
Qed.

End ListInDecFacts.
End CoqLoad_9bcfb1636b13.
