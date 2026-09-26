(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_49_theories_Data_Graph_GraphAdjList.v
   Target lemma: succs_add_edge_self_from_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2a969abfe5ee.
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

End ListInDecFacts.

Section AddVertexAddEdgeFacts.

Context {V : Type}.

Context {eq_dec : V -> V -> bool}.

Hypothesis eq_dec_ok :
  forall x y : V, eq_dec x y = true <-> x = y.

Local Instance rel_dec_of_eq_dec : RelDec (@eq V) :=
  {| rel_dec := eq_dec |}.

Context {map : Type}.

Local Notation adj_graph := (ExtLib.Data.Graph.GraphAdjList.adj_graph map).

Context `{Map V (list V) map}.

(* The library's [succs]/[add_vertex] take an explicit [Maps.Map] instance.
   We have it in the section via typeclass context, so make it implicit here
   to match the extracted proof scripts. *)
Arguments succs {V} {map} {Map} _ _.

Arguments add_vertex {V} {map} {Map} _ _.

Arguments add_edge {V} {map} {Map} {RelDec_V} _ _ _.

Hypothesis lookup_add_eq :
  forall (k : V) (vs : list V) (g : adj_graph),
    lookup k (add k vs g) = Some vs.

Hypothesis lookup_add_neq :
  forall (u k : V) (vs : list V) (g : adj_graph),
    u <> k ->
    lookup u (add k vs g) = lookup u g.

Hypothesis contains_spec :
  forall (k : V) (g : adj_graph),
    contains k g = true <-> exists vs, lookup k g = Some vs.

Lemma succs_lookup_some :
  forall (g : adj_graph) (v : V) (vs : list V),
    lookup v g = Some vs ->
    succs g v = vs.
Proof.
  intros g v vs Hlookup.
  unfold succs.
  rewrite Hlookup.
  reflexivity.
Qed.

Lemma add_edge_lookup_none_case :
  forall (f t : V) (g : adj_graph),
    lookup f g = None ->
    add_edge f t g = add f (t :: nil) g.
Proof.
  intros f t g Hl.
  unfold add_edge.
  rewrite Hl.
  reflexivity.
Qed.

Lemma lookup_add_edge_self_from_none :
  forall (f t : V) (g : adj_graph),
    lookup f g = None ->
    lookup f (add_edge f t g) = Some (t :: nil).
Proof.
  intros f t g Hl.
  rewrite (add_edge_lookup_none_case f t g Hl).
  apply lookup_add_eq.
Qed.


(* Extracted target lemma. *)
Lemma succs_add_edge_self_from_none :
  forall (f t : V) (g : adj_graph),
    lookup f g = None ->
    succs (add_edge f t g) f = t :: nil.
Proof.
  intros f t g Hl.
  apply succs_lookup_some.
  apply lookup_add_edge_self_from_none.
  exact Hl.
Qed.

End AddVertexAddEdgeFacts.
End CoqLoad_2a969abfe5ee.
