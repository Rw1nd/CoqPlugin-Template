(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_49_theories_Data_Graph_GraphAdjList.v
   Target lemma: contains_add_vertex_preserves
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_84273636e85d.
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

Lemma eq_dec_refl' :
  forall x : V, eq_dec x x = true.
Proof.
  intro x.
  apply (proj2 (eq_dec_ok x x)).
  reflexivity.
Qed.

Lemma contains_true_lookup_some :
  forall (k : V) (g : adj_graph),
    contains k g = true ->
    exists vs, lookup k g = Some vs.
Proof.
  intros k g Hcont.
  apply (proj1 (contains_spec k g)).
  exact Hcont.
Qed.

Lemma add_vertex_when_present :
  forall (v : V) (g : adj_graph),
    contains v g = true ->
    add_vertex v g = g.
Proof.
  intros v g Hc.
  unfold add_vertex.
  rewrite Hc.
  reflexivity.
Qed.

Lemma add_vertex_when_absent :
  forall (v : V) (g : adj_graph),
    contains v g = false ->
    add_vertex v g = add v nil g.
Proof.
  intros v g Hc.
  unfold add_vertex.
  rewrite Hc.
  reflexivity.
Qed.

Lemma lookup_add_vertex_other :
  forall (u v : V) (g : adj_graph),
    u <> v ->
    lookup u (add_vertex v g) = lookup u g.
Proof.
  intros u v g Hneq.
  destruct (contains v g) eqn:Hc.
  - rewrite (add_vertex_when_present v g Hc).
    reflexivity.
  - rewrite (add_vertex_when_absent v g Hc).
    apply lookup_add_neq.
    exact Hneq.
Qed.

Lemma lookup_add_vertex_self_some :
  forall (v : V) (g : adj_graph),
    exists vs, lookup v (add_vertex v g) = Some vs.
Proof.
  intros v g.
  destruct (contains v g) eqn:Hc.
  - rewrite (add_vertex_when_present v g Hc).
    apply contains_true_lookup_some.
    exact Hc.
  - rewrite (add_vertex_when_absent v g Hc).
    exists nil.
    apply lookup_add_eq.
Qed.

Lemma contains_add_vertex_self_true :
  forall (v : V) (g : adj_graph),
    contains v (add_vertex v g) = true.
Proof.
  intros v g.
  apply (proj2 (contains_spec v (add_vertex v g))).
  apply lookup_add_vertex_self_some.
Qed.


(* Extracted target lemma. *)
Lemma contains_add_vertex_preserves :
  forall (u v : V) (g : adj_graph),
    contains u g = true ->
    contains u (add_vertex v g) = true.
Proof.
  intros u v g Hu.
  destruct (eq_dec u v) eqn:E.
  - apply (proj1 (eq_dec_ok u v)) in E.
    subst.
    apply contains_add_vertex_self_true.
  - apply (proj2 (contains_spec u (add_vertex v g))).
    destruct (contains_true_lookup_some u g Hu) as [vs Hl].
    exists vs.
    rewrite (lookup_add_vertex_other u v g).
    + exact Hl.
    + intro Heq.
      subst.
      rewrite eq_dec_refl' in E.
      discriminate.
Qed.

End AddVertexAddEdgeFacts.
End CoqLoad_84273636e85d.
