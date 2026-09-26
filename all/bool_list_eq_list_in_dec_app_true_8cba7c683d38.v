(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_49_theories_Data_Graph_GraphAdjList.v
   Target lemma: list_in_dec_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8cba7c683d38.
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

Fixpoint list_in_dec (v : V) (ls : list V) : bool :=
  match ls with
  | nil => false
  | x :: ls' => if eq_dec x v then true else list_in_dec v ls'
  end.


(* Extracted target lemma. *)
Lemma list_in_dec_app :
  forall v ls1 ls2,
    list_in_dec v (ls1 ++ ls2) =
    if list_in_dec v ls1 then true else list_in_dec v ls2.
Proof.
  intros v ls1.
  induction ls1 as [| a ls1 IH]; intros ls2; simpl.
  - reflexivity.
  - destruct (eq_dec a v) eqn:E; simpl.
    + reflexivity.
    + rewrite IH. reflexivity.
Qed.

End ListInDecFacts.
End CoqLoad_8cba7c683d38.
