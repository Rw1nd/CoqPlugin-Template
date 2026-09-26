(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: well_formed_path_vertices_full
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e847690cc11f.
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

Theorem well_formed_successors_in_vertices :
  forall g : G,
    well_formed_graph g -> successors_in_vertices g.
Proof.
  intros g Hwf.
  destruct Hwf as [_ [_ Hin]].
  exact Hin.
Qed.

Theorem path_vertices :
  forall (g : G) (u v : V) (l : list V),
    successors_in_vertices g ->
    In u (verticies g) ->
    path g u v l ->
    Forall (fun x => In x (verticies g)) l.
Proof.
  intros g u v l Hsucc Hu Hp.
  revert Hu.
  induction Hp; intros Hu.
  - constructor.
  - constructor.
    + apply Hsucc with (u := u); assumption.
    + apply IHHp.
      apply Hsucc with (u := u); assumption.
Qed.

Theorem well_formed_path_vertices :
  forall (g : G) (u v : V) (l : list V),
    well_formed_graph g ->
    In u (verticies g) ->
    path g u v l ->
    Forall (fun x => In x (verticies g)) l.
Proof.
  intros g u v l Hwf Hu Hp.
  eapply path_vertices.
  - apply well_formed_successors_in_vertices. exact Hwf.
  - exact Hu.
  - exact Hp.
Qed.


(* Extracted target lemma. *)
Theorem well_formed_path_vertices_full :
  forall (g : G) (u v : V) (l : list V),
    well_formed_graph g ->
    In u (verticies g) ->
    path g u v l ->
    Forall (fun x => In x (verticies g)) (u :: l).
Proof.
  intros g u v l Hwf Hu Hp.
  constructor.
  - exact Hu.
  - eapply well_formed_path_vertices; eauto.
Qed.

End GraphTheory.
End CoqLoad_e847690cc11f.
