(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_49_theories_Data_Graph_GraphAdjList.v
   Target lemma: list_in_dec_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b01d1a6ed3cb.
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

Fixpoint list_in_dec (v : V) (ls : list V) : bool :=
  match ls with
  | nil => false
  | x :: ls' => if eq_dec x v then true else list_in_dec v ls'
  end.

Lemma list_in_dec_true_implies_in :
  forall v ls,
    list_in_dec v ls = true ->
    In v ls.
Proof.
  intros v ls.
  induction ls as [| a ls IH]; simpl; intro Hdec.
  - discriminate.
  - destruct (eq_dec a v) eqn:E.
    + left.
      apply (proj1 (eq_dec_ok a v)).
      exact E.
    + right.
      apply IH.
      exact Hdec.
Qed.

Lemma in_implies_list_in_dec_true :
  forall v ls,
    In v ls ->
    list_in_dec v ls = true.
Proof.
  intros v ls.
  induction ls as [| a ls IH]; simpl; intro H.
  - contradiction.
  - destruct H as [H | H].
    + subst.
      rewrite eq_dec_refl.
      reflexivity.
    + destruct (eq_dec a v) eqn:E.
      * reflexivity.
      * apply IH in H.
        exact H.
Qed.

Lemma list_in_dec_false_implies_not_in :
  forall v ls,
    list_in_dec v ls = false ->
    ~ In v ls.
Proof.
  intros v ls Hfalse Hin.
  apply in_implies_list_in_dec_true in Hin.
  rewrite Hfalse in Hin.
  discriminate.
Qed.

Lemma not_in_implies_list_in_dec_false :
  forall v ls,
    ~ In v ls ->
    list_in_dec v ls = false.
Proof.
  intros v ls Hnot.
  destruct (list_in_dec v ls) eqn:E.
  - exfalso.
    apply Hnot.
    apply list_in_dec_true_implies_in.
    exact E.
  - reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma list_in_dec_false_iff :
  forall v ls,
    list_in_dec v ls = false <-> ~ In v ls.
Proof.
  intros v ls.
  split.
  - apply list_in_dec_false_implies_not_in.
  - apply not_in_implies_list_in_dec_false.
Qed.

End ListInDecFacts.
End CoqLoad_b01d1a6ed3cb.
