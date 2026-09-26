(* Source: extracted_lemmas-gpt/VFA/VFA_2_Color.v
   Target lemma: PositiveMap_find_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9bed18dc09e1.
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

Lemma PositiveMap_find_map_some :
  forall A B (f : A -> B) (m : PositiveMap.t A) k v,
    PositiveMap.find k m = Some v ->
    PositiveMap.find k (PositiveMap.map f m) = Some (f v).
Proof.
  intros A B f m k v Hfind.
  apply PositiveMap.find_1.
  apply PositiveMap.map_1.
  apply PositiveMap.find_2.
  exact Hfind.
Qed.

Lemma PositiveMap_find_map_none :
  forall A B (f : A -> B) (m : PositiveMap.t A) k,
    PositiveMap.find k m = None ->
    PositiveMap.find k (PositiveMap.map f m) = None.
Proof.
  intros A B f m k Hfind.
  destruct (PositiveMap.find k (PositiveMap.map f m)) as [w|] eqn:Hmap.
  - exfalso.
    apply PositiveMap.find_2 in Hmap. (* MapsTo k w (map f m) *)
    assert (PositiveMap.In k (PositiveMap.map f m)) as HinMap.
    { exists w. exact Hmap. }
    apply PositiveMap.map_2 in HinMap. (* In k m *)
    destruct HinMap as [v HmapsTo].
    apply PositiveMap.find_1 in HmapsTo.
    rewrite Hfind in HmapsTo. discriminate.
  - reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma PositiveMap_find_map :
  forall A B (f : A -> B) (m : PositiveMap.t A) k,
    PositiveMap.find k (PositiveMap.map f m) = option_map f (PositiveMap.find k m).
Proof.
  intros A B f m k.
  destruct (PositiveMap.find k m) as [v|] eqn:Hfind.
  - rewrite (PositiveMap_find_map_some A B f m k v Hfind).
    reflexivity.
  - rewrite (PositiveMap_find_map_none A B f m k Hfind).
    reflexivity.
Qed.

End CoqLoad_9bed18dc09e1.
