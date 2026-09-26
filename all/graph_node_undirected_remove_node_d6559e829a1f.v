(* Source: extracted_lemmas-gpt/VFA/VFA_2_Color.v
   Target lemma: remove_node_preserves_undirected
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d6559e829a1f.
From Stdlib Require Import List.

From Stdlib Require Import Setoid.

From Stdlib Require Import FSets.

From Stdlib Require Import FMaps.

From Stdlib Require Import PArith.

From VFA Require Import Perm.

From Stdlib Require Import Recdef.

From Stdlib Require Import SetoidList.

From Stdlib Require Import MSets.MSetPositive.

From Stdlib Require Import Arith.PeanoNat.

From Stdlib Require Import Classes.RelationClasses.

Import ListNotations.

Definition node := positive.

Definition nodeset := PositiveSet.t.

Definition nodemap : Type -> Type := PositiveMap.t.

Definition graph := nodemap nodeset.

Definition coloring := PositiveMap.t node.

Definition adj (g : graph) (i : node) : nodeset :=
  match PositiveMap.find i g with
  | Some a => a
  | None => PositiveSet.empty
  end.

Definition remove_node (n : node) (g : graph) : graph :=
  PositiveMap.map (PositiveSet.remove n) (PositiveMap.remove n g).

Definition same_mod_10 (i j : nat) := i mod 10 = j mod 10.

Definition Mdomain {A} (m : PositiveMap.t A) : PositiveSet.t :=
  PositiveMap.fold (fun n _ s => PositiveSet.add n s) m PositiveSet.empty.

Definition nodes (g : graph) := Mdomain g.

Definition example_map : PositiveMap.t PositiveSet.t :=
  PositiveMap.add 3%positive PositiveSet.empty
    (PositiveMap.add 9%positive PositiveSet.empty
      (PositiveMap.add 2%positive PositiveSet.empty
        (PositiveMap.empty nodeset))).

Definition add_edge (e : node * node) (g : graph) : graph :=
  PositiveMap.add (fst e) (PositiveSet.add (snd e) (adj g (fst e)))
    (PositiveMap.add (snd e) (PositiveSet.add (fst e) (adj g (snd e))) g).

Definition mk_graph (el : list (node * node)) : graph :=
  fold_right add_edge (PositiveMap.empty nodeset) el.

Definition colors_of (f : coloring) (s : PositiveSet.t) : PositiveSet.t :=
  PositiveSet.fold
    (fun n s' =>
       match PositiveMap.find n f with
       | Some c => PositiveSet.add c s'
       | None => s'
       end)
    s PositiveSet.empty.

Definition subset_nodes (P : node -> nodeset -> bool) (g : graph) :=
  PositiveMap.fold (fun n a s => if P n a then PositiveSet.add n s else s) g PositiveSet.empty.

Definition no_selfloop (g : graph) := forall i, ~ PositiveSet.In i (adj g i).

Definition undirected (g : graph) :=
  forall i j, PositiveSet.In j (adj g i) -> PositiveSet.In i (adj g j).

Definition G :=
  mk_graph
    [(5%positive, 6%positive);
     (6%positive, 2%positive);
     (5%positive, 2%positive);
     (1%positive, 5%positive);
     (1%positive, 2%positive);
     (2%positive, 4%positive);
     (1%positive, 4%positive)].

Definition coloring_ok (p : PositiveSet.t) (g : graph) (f : coloring) :=
  forall i j,
    PositiveSet.In j (adj g i) ->
    (forall ci, PositiveMap.find i f = Some ci -> PositiveSet.In ci p) /\
    (forall ci cj,
        PositiveMap.find i f = Some ci ->
        PositiveMap.find j f = Some cj ->
        ci <> cj).

Definition low_deg (K : nat) (n : node) (a : nodeset) : bool :=
  PositiveSet.cardinal a <? K.

Definition palette : PositiveSet.t :=
  fold_right PositiveSet.add PositiveSet.empty
    [1%positive; 2%positive; 3%positive].

Definition select (_ : nat) (g : graph) : list node :=
  PositiveSet.elements (nodes g).

Definition color1 (p : PositiveSet.t) (g : graph) (n : node) (f : coloring) : coloring :=
  match PositiveSet.choose (PositiveSet.diff p (colors_of f (adj g n))) with
  | Some c => PositiveMap.add n c f
  | None => f
  end.

Definition color (p : PositiveSet.t) (g : graph) : coloring :=
  fold_right (color1 p g) (PositiveMap.empty node) (select (PositiveSet.cardinal p) g).

Definition coloring_in_palette (p : PositiveSet.t) (f : coloring) : Prop :=
  forall n c, PositiveMap.find n f = Some c -> PositiveSet.In c p.

Global Instance same_mod_10_Equivalence : Equivalence same_mod_10.
Proof.
  split.
  - intros x. unfold same_mod_10. reflexivity.
  - intros x y H. unfold same_mod_10 in *. now symmetry.
  - intros x y z Hxy Hyz. unfold same_mod_10 in *. transitivity (y mod 10); assumption.
Qed.

Lemma PositiveSet_not_in_empty :
  forall x, ~ PositiveSet.In x PositiveSet.empty.
Proof.
  intros x.
  exact (PositiveSet.empty_spec (a:=x)).
Qed.

Lemma remove_node_adj_self_empty :
  forall g n,
    adj (remove_node n g) n = PositiveSet.empty.
Proof.
  intros g n.
Admitted.

Lemma remove_node_in_adj_iff :
  forall g n i j,
    i <> n ->
    (PositiveSet.In j (adj (remove_node n g) i) <->
     PositiveSet.In j (adj g i) /\ j <> n).
Proof.
  intros g n i j Hneq.
Admitted.

Lemma remove_node_in_adj_full_iff :
  forall g n i j,
    PositiveSet.In j (adj (remove_node n g) i) <->
    i <> n /\ j <> n /\ PositiveSet.In j (adj g i).
Proof.
  intros g n i j.
  destruct (Pos.eq_dec i n) as [Heq|Hneq].
  - subst i.
    rewrite remove_node_adj_self_empty.
    split; intro H.
    + apply PositiveSet_not_in_empty in H. contradiction.
    + destruct H as [H _]. contradiction.
  - rewrite remove_node_in_adj_iff by exact Hneq.
    firstorder.
Qed.


(* Extracted target lemma. *)
Lemma remove_node_preserves_undirected :
  forall g n,
    undirected g ->
    undirected (remove_node n g).
Proof.
  intros g n Hund i j Hij.
  apply (proj1 (remove_node_in_adj_full_iff g n i j)) in Hij.
  destruct Hij as [Hi [Hj Hold]].
  apply (proj2 (remove_node_in_adj_full_iff g n j i)).
  repeat split; try assumption.
  apply Hund. exact Hold.
Qed.

End CoqLoad_d6559e829a1f.
