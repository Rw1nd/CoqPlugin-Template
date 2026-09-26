(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbadd_contains_leaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60c5a626fe20.
From Coq Require Import List Compare_dec Sorting.Permutation.

From Huffman Require Import AuxLib Code Build ISort UniqueKey PBTree.

Import ListNotations.

Set Implicit Arguments.

Section PBTreeFacts.

Context {A : Type}.

Variable empty : A.

Definition prefix_false_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, false :: b1)
  end.

Definition prefix_true_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, true :: b1)
  end.

Lemma in_map_prefix_false :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) l -> In (a, false :: bits) (map prefix_false_pair l).
Proof.
  intros l a bits H.
  apply (in_map (A:=A * list bool) (B:=A * list bool)
                 prefix_false_pair l (a, bits)).
  exact H.
Qed.

Lemma in_map_prefix_true :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) l -> In (a, true :: bits) (map prefix_true_pair l).
Proof.
  intros l a bits H.
  apply (in_map (A:=A * list bool) (B:=A * list bool)
                 prefix_true_pair l (a, bits)).
  exact H.
Qed.

Lemma in_map_prefix_false_inv :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) (map prefix_false_pair l) ->
    exists cs, bits = false :: cs /\ In (a, cs) l.
Proof.
  intros l a bits H.
  apply in_map_iff in H.
  destruct H as [[a' cs] [Heq Hin]].
  simpl in Heq.
  inversion Heq; subst.
  exists cs.
  split; auto.
Qed.

Lemma in_map_prefix_true_inv :
  forall (l : list (A * list bool)) (a : A) (bits : list bool),
    In (a, bits) (map prefix_true_pair l) ->
    exists cs, bits = true :: cs /\ In (a, cs) l.
Proof.
  intros l a bits H.
  apply in_map_iff in H.
  destruct H as [[a' cs] [Heq Hin]].
  simpl in Heq.
  inversion Heq; subst.
  exists cs.
  split; auto.
Qed.

Lemma in_compute_pbcode_pbnode_l :
  forall l r : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode l) ->
    In (a, false :: bits) (compute_pbcode (pbnode l r)).
Proof.
  intros l r a bits H.
  simpl.
  apply in_or_app.
  left.
  change (In (a, false :: bits) (map prefix_false_pair (compute_pbcode l))).
  apply in_map_prefix_false.
  exact H.
Qed.

Lemma in_compute_pbcode_pbnode_r :
  forall l r : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode r) ->
    In (a, true :: bits) (compute_pbcode (pbnode l r)).
Proof.
  intros l r a bits H.
  simpl.
  apply in_or_app.
  right.
  change (In (a, true :: bits) (map prefix_true_pair (compute_pbcode r))).
  apply in_map_prefix_true.
  exact H.
Qed.

Lemma in_compute_pbcode_pbleft_inv :
  forall t : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode (pbleft t)) ->
    exists cs, bits = false :: cs /\ In (a, cs) (compute_pbcode t).
Proof.
  intros t a bits H.
  simpl in H.
  change (In (a, bits) (map prefix_false_pair (compute_pbcode t))) in H.
  apply in_map_prefix_false_inv in H.
  exact H.
Qed.

Lemma in_compute_pbcode_pbright_inv :
  forall t : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode (pbright t)) ->
    exists cs, bits = true :: cs /\ In (a, cs) (compute_pbcode t).
Proof.
  intros t a bits H.
  simpl in H.
  change (In (a, bits) (map prefix_true_pair (compute_pbcode t))) in H.
  apply in_map_prefix_true_inv in H.
  exact H.
Qed.

Lemma in_compute_pbcode_pbnode_inv :
  forall l r : pbtree A, forall a : A, forall bits : list bool,
    In (a, bits) (compute_pbcode (pbnode l r)) ->
    (exists cs, bits = false :: cs /\ In (a, cs) (compute_pbcode l)) \/
    (exists cs, bits = true :: cs /\ In (a, cs) (compute_pbcode r)).
Proof.
  intros l r a bits H.
  simpl in H.
  apply in_app_iff in H.
  destruct H as [H | H].
  - left.
    change (In (a, bits) (map prefix_false_pair (compute_pbcode l))) in H.
    apply in_map_prefix_false_inv in H.
    exact H.
  - right.
    change (In (a, bits) (map prefix_true_pair (compute_pbcode r))) in H.
    apply in_map_prefix_true_inv in H.
    exact H.
Qed.

Theorem in_all_pbleaves_iff_compute_pbcode :
  forall t : pbtree A, forall x : A,
    In x (all_pbleaves t) <-> exists bits, In (x, bits) (compute_pbcode t).
Proof.
  induction t as [a|t IH|t IH|l IHl r IHr]; intro x; simpl.
  - split.
    + intros [H | H].
      * subst.
        exists [].
        simpl.
        auto.
      * contradiction.
    + intros [bits H].
      simpl in H.
      destruct H as [H | H].
      * inversion H; subst.
        simpl.
        auto.
      * contradiction.
  - split.
    + intro H.
      destruct (IH x) as [IH1 IH2].
      apply IH1 in H.
      destruct H as [bits H].
      exists (false :: bits).
      change (In (x, false :: bits) (map prefix_false_pair (compute_pbcode t))).
      apply in_map_prefix_false.
      exact H.
    + intros [bits H].
      destruct (IH x) as [IH1 IH2].
      apply in_compute_pbcode_pbleft_inv in H.
      destruct H as [cs [Heq Hin]].
      inversion Heq; subst.
      apply IH2.
      exists cs.
      exact Hin.
  - split.
    + intro H.
      destruct (IH x) as [IH1 IH2].
      apply IH1 in H.
      destruct H as [bits H].
      exists (true :: bits).
      change (In (x, true :: bits) (map prefix_true_pair (compute_pbcode t))).
      apply in_map_prefix_true.
      exact H.
    + intros [bits H].
      destruct (IH x) as [IH1 IH2].
      apply in_compute_pbcode_pbright_inv in H.
      destruct H as [cs [Heq Hin]].
      inversion Heq; subst.
      apply IH2.
      exists cs.
      exact Hin.
  - split.
    + intro H.
      apply in_app_iff in H.
      destruct H as [H | H].
      * destruct (IHl x) as [IH1 IH2].
        apply IH1 in H.
        destruct H as [bits H].
        exists (false :: bits).
        apply in_compute_pbcode_pbnode_l.
        exact H.
      * destruct (IHr x) as [IH1 IH2].
        apply IH1 in H.
        destruct H as [bits H].
        exists (true :: bits).
        apply in_compute_pbcode_pbnode_r.
        exact H.
    + intros [bits H].
      apply in_compute_pbcode_pbnode_inv in H.
      destruct H as [[cs [Heq Hin]] | [cs [Heq Hin]]].
      * inversion Heq; subst.
        apply in_app_iff.
        left.
        destruct (IHl x) as [IH1 IH2].
        apply IH2.
        exists cs.
        exact Hin.
      * inversion Heq; subst.
        apply in_app_iff.
        right.
        destruct (IHr x) as [IH1 IH2].
        apply IH2.
        exists cs.
        exact Hin.
Qed.

Theorem pbadd_contains_code :
  forall a : A, forall t : pbtree A, forall bits : list bool,
    In (a, bits) (compute_pbcode (pbadd empty a t bits)).
Proof.
  intros a t bits.
  revert t.
  induction bits as [|b bits IH]; intros t; simpl.
  - left.
    reflexivity.
  - destruct b.
    + destruct t as [x|t1|t2|t1 t2]; simpl.
      * change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_true.
        apply IH.
      * apply in_or_app.
        right.
        change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_true.
        apply IH.
      * change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a t2 bits)))).
        apply in_map_prefix_true.
        apply IH.
      * apply in_or_app.
        right.
        change (In (a, true :: bits)
                 (map prefix_true_pair (compute_pbcode (pbadd empty a t2 bits)))).
        apply in_map_prefix_true.
        apply IH.
    + destruct t as [x|t1|t2|t1 t2]; simpl.
      * change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_false.
        apply IH.
      * change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a t1 bits)))).
        apply in_map_prefix_false.
        apply IH.
      * apply in_or_app.
        left.
        change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a (pbleaf empty) bits)))).
        apply in_map_prefix_false.
        apply IH.
      * apply in_or_app.
        left.
        change (In (a, false :: bits)
                 (map prefix_false_pair (compute_pbcode (pbadd empty a t1 bits)))).
        apply in_map_prefix_false.
        apply IH.
Qed.


(* Extracted target lemma. *)
Corollary pbadd_contains_leaf :
  forall a : A, forall t : pbtree A, forall bits : list bool,
    In a (all_pbleaves (pbadd empty a t bits)).
Proof.
  intros a t bits.
  apply (proj2 (in_all_pbleaves_iff_compute_pbcode (pbadd empty a t bits) a)).
  exists bits.
  apply pbadd_contains_code.
Qed.

End PBTreeFacts.
End CoqLoad_60c5a626fe20.
