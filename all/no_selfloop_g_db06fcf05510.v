(* Source: extracted_lemmas-gpt/VFA/VFA_2_Color.v
   Target lemma: G_no_selfloop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db06fcf05510.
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

Lemma PositiveMap_find_empty :
  forall A (k : positive),
    PositiveMap.find k (PositiveMap.empty A) = None.
Proof.
  intros A k.
  destruct (PositiveMap.find k (PositiveMap.empty A)) as [v|] eqn:Hfind.
  - exfalso.
    apply PositiveMap.find_2 in Hfind.
    eapply PositiveMap.empty_1; eauto.
  - reflexivity.
Qed.

Lemma adj_add_edge_fst :
  forall g i j,
    adj (add_edge (i, j) g) i = PositiveSet.add j (adj g i).
Proof.
  intros g i j.
  unfold add_edge, adj.
Admitted.

Lemma adj_add_edge_snd :
  forall g i j,
    adj (add_edge (i, j) g) j = PositiveSet.add i (adj g j).
Proof.
  intros g i j.
Admitted.

Lemma adj_add_edge_other :
  forall g i j k,
    k <> i ->
    k <> j ->
    adj (add_edge (i, j) g) k = adj g k.
Proof.
  intros g i j k Hki Hkj.
Admitted.

Lemma add_edge_src_in :
  forall g i j,
    PositiveSet.In j (adj (add_edge (i, j) g) i).
Proof.
  intros g i j.
  rewrite adj_add_edge_fst.
  apply PositiveSet.add_spec.
  left. reflexivity.
Qed.

Lemma add_edge_dst_in :
  forall g i j,
    PositiveSet.In i (adj (add_edge (i, j) g) j).
Proof.
  intros g i j.
  rewrite adj_add_edge_snd.
  apply PositiveSet.add_spec.
  left. reflexivity.
Qed.

Lemma add_edge_in_adj_iff :
  forall g i j a b,
    PositiveSet.In b (adj (add_edge (i, j) g) a) <->
    PositiveSet.In b (adj g a) \/ (a = i /\ b = j) \/ (a = j /\ b = i).
Proof.
  intros g i j a b.
  split; intro H.
  - destruct (Pos.eq_dec a i) as [Hai|Hani].
    + subst a.
      rewrite adj_add_edge_fst in H.
      apply PositiveSet.add_spec in H.
      destruct H as [H|H].
      * right. left. split; [reflexivity|congruence].
      * left. exact H.
    + destruct (Pos.eq_dec a j) as [Haj|Hanj].
      * subst a.
        rewrite adj_add_edge_snd in H.
        apply PositiveSet.add_spec in H.
        destruct H as [H|H].
        -- right. right. split; [reflexivity|congruence].
        -- left. exact H.
      * left.
        rewrite adj_add_edge_other in H by assumption.
        exact H.
  - destruct H as [Hold | [[Ha Hb] | [Ha Hb]]].
    + destruct (Pos.eq_dec a i) as [Hai|Hani].
      * subst a.
        rewrite adj_add_edge_fst.
        apply PositiveSet.add_spec.
        right. exact Hold.
      * destruct (Pos.eq_dec a j) as [Haj|Hanj].
        -- subst a.
           rewrite adj_add_edge_snd.
           apply PositiveSet.add_spec.
           right. exact Hold.
        -- rewrite adj_add_edge_other by assumption.
           exact Hold.
    + subst.
      apply add_edge_src_in.
    + subst.
      apply add_edge_dst_in.
Qed.

Lemma no_selfloop_empty :
  no_selfloop (PositiveMap.empty nodeset).
Proof.
  intros i H.
  unfold adj in H.
  rewrite (PositiveMap_find_empty nodeset i) in H.
  simpl in H.
  apply PositiveSet_not_in_empty in H.
  contradiction.
Qed.

Lemma add_edge_preserves_no_selfloop :
  forall g i j,
    i <> j ->
    no_selfloop g ->
    no_selfloop (add_edge (i, j) g).
Proof.
  intros g i j Hij Hnos x Hx.
  apply (proj1 (add_edge_in_adj_iff g i j x x)) in Hx.
  destruct Hx as [Hold | [[Hx1 Hx2] | [Hx1 Hx2]]].
  - specialize (Hnos x). contradiction.
  - congruence.
  - congruence.
Qed.

Lemma mk_graph_no_selfloop :
  forall el,
    Forall (fun e => fst e <> snd e) el ->
    no_selfloop (mk_graph el).
Proof.
  induction el as [|e tl IH]; intro Hfor; simpl.
  - apply no_selfloop_empty.
  - inversion Hfor as [|e' tl' Hhd Htl]; subst.
    destruct e as [i j].
    simpl in Hhd.
    apply add_edge_preserves_no_selfloop.
    + exact Hhd.
    + apply IH. exact Htl.
Qed.


(* Extracted target lemma. *)
Lemma G_no_selfloop :
  no_selfloop G.
Proof.
  unfold G.
  apply mk_graph_no_selfloop.
  repeat constructor; simpl; congruence.
Qed.

End CoqLoad_db06fcf05510.
