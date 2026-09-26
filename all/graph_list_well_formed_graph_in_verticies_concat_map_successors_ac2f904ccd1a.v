(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: well_formed_concat_map_successors_in_vertices
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac2f904ccd1a.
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

Lemma in_concat_map_iff_custom :
  forall (x : B) (l : list A),
    In x (concat (map f l)) <-> exists a, In a l /\ In x (f a).
Proof.
  intros x l.
  induction l as [|a l IH]; simpl.
  - split; intros H.
    + contradiction.
    + destruct H as [a [H _]]. contradiction.
  - split; intros H.
    + apply in_app_or in H.
      destruct H as [H | H].
      * exists a. split.
        -- left. reflexivity.
        -- exact H.
      * apply IH in H.
        destruct H as [b [Hb1 Hb2]].
        exists b. split.
        -- right. exact Hb1.
        -- exact Hb2.
    + destruct H as [b [[Hb | Hb] Hx]].
      * subst b. apply in_or_app. left. exact Hx.
      * apply in_or_app. right. apply IH.
        exists b. split; assumption.
Qed.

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

Theorem in_concat_map_successors_iff :
  forall (g : G) (vs : list V) (v : V),
    In v (concat (map (successors g) vs)) <->
    exists u, In u vs /\ edge g u v.
Proof.
  intros g vs v.
  unfold edge.
  apply in_concat_map_iff_custom.
Qed.

Theorem concat_map_successors_in_vertices :
  forall (g : G) (vs : list V) (v : V),
    successors_in_vertices g ->
    (forall u, In u vs -> In u (verticies g)) ->
    In v (concat (map (successors g) vs)) ->
    In v (verticies g).
Proof.
  intros g vs v Hsucc Hvs HIn.
  apply in_concat_map_successors_iff in HIn.
  destruct HIn as [u [Hu Hed]].
  apply Hsucc with (u := u).
  - apply Hvs. exact Hu.
  - exact Hed.
Qed.


(* Extracted target lemma. *)
Theorem well_formed_concat_map_successors_in_vertices :
  forall (g : G) (vs : list V) (v : V),
    well_formed_graph g ->
    (forall u, In u vs -> In u (verticies g)) ->
    In v (concat (map (successors g) vs)) ->
    In v (verticies g).
Proof.
  intros g vs v Hwf Hvs HIn.
  eapply concat_map_successors_in_vertices.
  - apply well_formed_successors_in_vertices. exact Hwf.
  - exact Hvs.
  - exact HIn.
Qed.

End GraphTheory.
End CoqLoad_ac2f904ccd1a.
