(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: edge_endpoints_in_vertices
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3ddac859dddb.
Require Import Coq.Lists.List.

Require Import Coq.Bool.Bool.

Require Import Coq.Arith.Arith.

Require Import Coq.Relations.Relation_Definitions.

Require Import Coq.Sorting.Permutation.

Require Import Coq.micromega.Lia.

Import ListNotations.

Set Implicit Arguments.

Class Graph (V G : Type) : Type := {
  verticies : G -> list V;
  successors : G -> V -> list V
}.

Section ListLemmas.

Variable A : Type.

End ListLemmas.

Section ConcatMapLemmas.

Variables A B : Type.

Variable f : A -> list B.

End ConcatMapLemmas.

Section GraphTheory.

Context {V G : Type}.

Context `{Graph V G}.

Definition edge (g : G) (u v : V) : Prop :=
  In v (successors g u).

Inductive path (g : G) : V -> V -> list V -> Prop :=
| path_refl : forall u, path g u u []
| path_step : forall u v w l,
    edge g u v ->
    path g v w l ->
    path g u w (v :: l).

Inductive reachable (g : G) : V -> V -> Prop :=
| reachable_refl : forall u, reachable g u u
| reachable_step : forall u v w,
    edge g u v ->
    reachable g v w ->
    reachable g u w.

Definition vertices_nodup (g : G) : Prop :=
  NoDup (verticies g).

Definition successors_nodup (g : G) : Prop :=
  forall u, NoDup (successors g u).

Definition successors_in_vertices (g : G) : Prop :=
  forall u v, In u (verticies g) -> In v (successors g u) -> In v (verticies g).

Definition successors_of_non_vertex_empty (g : G) : Prop :=
  forall u, ~ In u (verticies g) -> successors g u = [].

Definition well_formed_graph (g : G) : Prop :=
  vertices_nodup g /\ successors_nodup g /\ successors_in_vertices g.

Definition undirected (g : G) : Prop :=
  forall u v, edge g u v -> edge g v u.

Definition connected (g : G) : Prop :=
  forall u v, In u (verticies g) -> In v (verticies g) -> reachable g u v.

Definition strongly_connected (g : G) : Prop :=
  forall u v, In u (verticies g) -> In v (verticies g) ->
    reachable g u v /\ reachable g v u.

Definition nonempty_path (g : G) (u v : V) : Prop :=
  exists l, path g u v l /\ l <> [].

Definition acyclic (g : G) : Prop :=
  forall v, In v (verticies g) -> ~ nonempty_path g v v.

Theorem successors_of_non_vertex_empty_no_edge :
  forall (g : G) (u v : V),
    successors_of_non_vertex_empty g ->
    ~ In u (verticies g) ->
    ~ edge g u v.
Proof.
  intros g u v Hempty Hnotin Hed.
  unfold edge in Hed.
  rewrite (Hempty u Hnotin) in Hed.
  contradiction.
Qed.

Theorem edge_source_in_vertices_dec :
  forall (g : G) (u v : V),
    (forall x y : V, {x = y} + {x <> y}) ->
    successors_of_non_vertex_empty g ->
    edge g u v ->
    In u (verticies g).
Proof.
  intros g u v dec Hempty Hed.
  destruct (In_dec dec u (verticies g)) as [Hu | Hnot].
  - exact Hu.
  - exfalso.
    eapply successors_of_non_vertex_empty_no_edge; eauto.
Qed.


(* Extracted target lemma. *)
Theorem edge_endpoints_in_vertices :
  forall (g : G) (u v : V),
    (forall x y : V, {x = y} + {x <> y}) ->
    successors_in_vertices g ->
    successors_of_non_vertex_empty g ->
    edge g u v ->
    In u (verticies g) /\ In v (verticies g).
Proof.
  intros g u v dec Hsucc Hempty Hed.
  split.
  - apply edge_source_in_vertices_dec with (v := v); assumption.
  - apply Hsucc with (u := u).
    + apply edge_source_in_vertices_dec with (v := v); assumption.
    + exact Hed.
Qed.

End GraphTheory.
End CoqLoad_3ddac859dddb.
