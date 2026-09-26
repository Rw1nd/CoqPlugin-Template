(* Source: extracted_lemmas-gpt/VFA/VFA_2_Color.v
   Target lemma: color_in_palette
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c3a6f9ae41de.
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

Lemma PositiveMap_find_add_eq :
  forall A (m : PositiveMap.t A) k v,
    PositiveMap.find k (PositiveMap.add k v m) = Some v.
Proof.
  intros A m k v.
  apply PositiveMap.find_1.
  apply PositiveMap.add_1.
  reflexivity.
Qed.

Lemma PositiveMap_find_add_neq :
  forall A (m : PositiveMap.t A) k1 k2 v,
    k1 <> k2 ->
    PositiveMap.find k1 (PositiveMap.add k2 v m) = PositiveMap.find k1 m.
Proof.
  intros A m k1 k2 v Hneq.
  destruct (PositiveMap.find k1 m) as [a|] eqn:Hfind.
  - apply PositiveMap.find_1.
    apply PositiveMap.add_2.
    + intro Heq. apply Hneq. symmetry. exact Heq.
    + apply PositiveMap.find_2. exact Hfind.
  - destruct (PositiveMap.find k1 (PositiveMap.add k2 v m)) as [a|] eqn:Hfind'.
    + exfalso.
      apply PositiveMap.find_2 in Hfind'.
      eapply PositiveMap.add_3 in Hfind'; eauto.
      apply PositiveMap.find_1 in Hfind'.
      rewrite Hfind in Hfind'. discriminate.
    + reflexivity.
Qed.

Lemma color1_chosen_in_palette :
  forall p g n f c,
    PositiveSet.choose (PositiveSet.diff p (colors_of f (adj g n))) = Some c ->
    PositiveSet.In c p.
Proof.
  intros p g n f c Hchoose.
  apply PositiveSet.choose_spec1 in Hchoose.
  apply PositiveSet.diff_spec in Hchoose.
  tauto.
Qed.

Lemma coloring_in_palette_empty :
  forall p,
    coloring_in_palette p (PositiveMap.empty node).
Proof.
  intros p n c Hfind.
  rewrite (PositiveMap_find_empty node n) in Hfind.
  discriminate.
Qed.

Lemma color1_preserves_coloring_in_palette :
  forall p g n f,
    coloring_in_palette p f ->
    coloring_in_palette p (color1 p g n f).
Proof.
  intros p g n f Hpal i c Hfind.
  destruct (Pos.eq_dec i n) as [Heq|Hneq].
  - subst i.
    unfold color1 in Hfind.
    destruct (PositiveSet.choose (PositiveSet.diff p (colors_of f (adj g n)))) as [c0|] eqn:Hchoose.
    + simpl in Hfind.
      simpl in Hfind.
      pose proof (PositiveMap_find_add_eq node f n c0) as Hadd.
      assert (Some c0 = Some c) as Hopt.
      {
        transitivity (PositiveMap.find n (PositiveMap.add n c0 f)).
        - symmetry. exact Hadd.
        - exact Hfind.
      }
      inversion Hopt. subst c.
      apply (color1_chosen_in_palette p g n f c0).
      exact Hchoose.
    + exact (Hpal n c Hfind).
  - unfold color1 in Hfind.
    destruct (PositiveSet.choose (PositiveSet.diff p (colors_of f (adj g n)))) as [c0|] eqn:Hchoose.
    + simpl in Hfind.
      simpl in Hfind.
      assert (PositiveMap.find i f = Some c) as Hfind'.
      {
        transitivity (PositiveMap.find i (PositiveMap.add n c0 f)).
        - symmetry.
          exact (PositiveMap_find_add_neq node f i n c0 Hneq).
        - exact Hfind.
      }
      exact (Hpal i c Hfind').
    + exact (Hpal i c Hfind).
Qed.

Lemma fold_right_color1_preserves_coloring_in_palette :
  forall l p g f,
    coloring_in_palette p f ->
    coloring_in_palette p (fold_right (color1 p g) f l).
Proof.
  induction l as [|x xs IH]; intros p g f Hf; simpl.
  - exact Hf.
  - apply color1_preserves_coloring_in_palette.
    apply IH.
    exact Hf.
Qed.


(* Extracted target lemma. *)
Theorem color_in_palette :
  forall p g n c,
    PositiveMap.find n (color p g) = Some c ->
    PositiveSet.In c p.
Proof.
  intros p g n c Hfind.
  unfold color in Hfind.
  pose proof
    (fold_right_color1_preserves_coloring_in_palette
       (select (PositiveSet.cardinal p) g) p g (PositiveMap.empty node)
       (coloring_in_palette_empty p)) as Hpal.
  exact (Hpal n c Hfind).
Qed.

End CoqLoad_c3a6f9ae41de.
