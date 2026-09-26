(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: NoDup_map_snd_compute_pbcode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_143eb73a7763.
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

Lemma NoDup_app_disjoint :
  forall (X : Type) (l1 l2 : list X),
    NoDup l1 ->
    NoDup l2 ->
    (forall x : X, In x l1 -> In x l2 -> False) ->
    NoDup (l1 ++ l2).
Proof.
  intros X l1 l2 H1 H2 Hdis.
  induction H1 as [|x l1 Hnotin Hnd IH].
  - simpl.
    exact H2.
  - simpl.
    constructor.
    + intro Hin.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      * apply Hnotin.
        exact Hin.
      * eapply Hdis.
        -- left. reflexivity.
        -- exact Hin.
    + apply IH.
      intros y Hy1 Hy2.
      eapply Hdis.
      * right. exact Hy1.
      * exact Hy2.
Qed.

Lemma map_snd_prefix_false_pair :
  forall l : list (A * list bool),
    map snd (map prefix_false_pair l) = map (fun bs => false :: bs) (map snd l).
Proof.
  induction l as [|[a bits] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma map_snd_prefix_true_pair :
  forall l : list (A * list bool),
    map snd (map prefix_true_pair l) = map (fun bs => true :: bs) (map snd l).
Proof.
  induction l as [|[a bits] l IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma in_map_cons_bool_inv :
  forall (b : bool) (ls : list (list bool)) (x : list bool),
    In (b :: x) (map (fun y => b :: y) ls) -> In x ls.
Proof.
  intros b ls.
  induction ls as [|y ls IH]; intros x H; simpl in H.
  - contradiction.
  - destruct H as [H | H].
    + inversion H; subst.
      left.
      reflexivity.
    + right.
      apply IH.
      exact H.
Qed.

Lemma NoDup_map_cons_bool :
  forall (b : bool) (ls : list (list bool)),
    NoDup ls -> NoDup (map (fun x => b :: x) ls).
Proof.
  intros b ls H.
  induction H as [|x ls Hnotin Hnd IH].
  - simpl.
    constructor.
  - simpl.
    constructor.
    + intro Hin.
      apply in_map_cons_bool_inv in Hin.
      contradiction.
    + exact IH.
Qed.

Lemma prefixed_false_true_disjoint :
  forall (l1 l2 : list (list bool)) (x : list bool),
    In x (map (fun bs => false :: bs) l1) ->
    In x (map (fun bs => true :: bs) l2) ->
    False.
Proof.
  intros l1 l2 x Hf Ht.
  apply in_map_iff in Hf.
  apply in_map_iff in Ht.
  destruct Hf as [u [Hu _]].
  destruct Ht as [v [Hv _]].
  rewrite <- Hu in Hv.
  discriminate.
Qed.


(* Extracted target lemma. *)
Theorem NoDup_map_snd_compute_pbcode :
  forall t : pbtree A, NoDup (map snd (compute_pbcode t)).
Proof.
  induction t as [a|t IH|t IH|l IHl r IHr]; simpl.
  - constructor.
    + intro Hin.
      inversion Hin.
    + constructor.
  - rewrite map_snd_prefix_false_pair.
    apply NoDup_map_cons_bool.
    exact IH.
  - rewrite map_snd_prefix_true_pair.
    apply NoDup_map_cons_bool.
    exact IH.
  - rewrite map_app.
    rewrite map_snd_prefix_false_pair.
    rewrite map_snd_prefix_true_pair.
    apply (NoDup_app_disjoint (X := list bool)).
    + apply NoDup_map_cons_bool.
      exact IHl.
    + apply NoDup_map_cons_bool.
      exact IHr.
    + intros x Hx Hy.
      eapply prefixed_false_true_disjoint; eauto.
Qed.

End PBTreeFacts.
End CoqLoad_143eb73a7763.
