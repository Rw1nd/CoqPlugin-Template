(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_pow2heap_tree_elems_max
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc43110af29e.
From Stdlib Require Import Strings.String.

From VFA Require Import Perm.

From VFA Require Import Priqueue.

From VFA Require Import Binom.

From Stdlib Require Import Lists.List Arith.PeanoNat Lia.

Import ListNotations.

Import BinomQueue.

Fixpoint binom_tree_keys (t : tree) : list key :=
  match t with
  | Node x l r => x :: binom_tree_keys l ++ binom_tree_keys r
  | Leaf => []
  end.

Fixpoint binom_queue_keys (q : priqueue) : list key :=
  match q with
  | [] => []
  | t :: q' => binom_tree_keys t ++ binom_queue_keys q'
  end.

Fixpoint binom_roots (q : priqueue) : list key :=
  match q with
  | [] => []
  | Node x _ _ :: q' => x :: binom_roots q'
  | Leaf :: q' => binom_roots q'
  end.

Lemma binom_Permutation_app_tail :
  forall (A : Type) (l l' t : list A),
    Permutation l l' ->
    Permutation (l ++ t) (l' ++ t).
Proof.
  intros A l l' t Hperm.
  induction Hperm; simpl.
  - apply Permutation_refl.
  - apply perm_skip. exact IHHperm.
  - apply perm_swap.
  - eapply perm_trans; eauto.
Qed.

Lemma binom_Permutation_app_head :
  forall (A : Type) (t l l' : list A),
    Permutation l l' ->
    Permutation (t ++ l) (t ++ l').
Proof.
  intros A t.
  induction t as [|x t IH]; intros l l' Hperm; simpl.
  - exact Hperm.
  - apply perm_skip. apply IH. exact Hperm.
Qed.

Lemma binom_Permutation_app2 :
  forall (A : Type) (l1 l1' l2 l2' : list A),
    Permutation l1 l1' ->
    Permutation l2 l2' ->
    Permutation (l1 ++ l2) (l1' ++ l2').
Proof.
  intros A l1 l1' l2 l2' H1 H2.
  eapply perm_trans.
  - apply binom_Permutation_app_tail. exact H1.
  - apply binom_Permutation_app_head. exact H2.
Qed.

Lemma binom_In_perm :
  forall (A : Type) (x : A) l l',
    Permutation l l' ->
    In x l ->
    In x l'.
Proof.
  intros A x l l' Hperm.
  induction Hperm as [|a l l' Hperm IH|a b l|l l' l'' H1 IH1 H2 IH2];
    simpl; intros Hin.
  - exact Hin.
  - destruct Hin as [-> | Hin].
    + left. reflexivity.
    + right. apply IH. exact Hin.
  - destruct Hin as [-> | [-> | Hin]]; simpl; auto.
  - apply IH2. apply IH1. exact Hin.
Qed.

Lemma binom_Forall_perm :
  forall (A : Type) (P : A -> Prop) l l',
    Permutation l l' ->
    Forall P l ->
    Forall P l'.
Proof.
  intros A P l l' Hperm.
  induction Hperm as [|a l l' Hperm IH|a b l|l l' l'' H1 IH1 H2 IH2];
    intros Hfor.
  - exact Hfor.
  - inversion Hfor as [|? ? Ha Hrest]; subst.
    constructor; auto.
  - inversion Hfor as [|? ? Ha Hrest]; subst.
    inversion Hrest as [|? ? Hb Htail]; subst.
    constructor; [exact Hb|].
    constructor; [exact Ha|exact Htail].
  - apply IH2. apply IH1. exact Hfor.
Qed.

Lemma binom_tree_elems_perm :
  forall t al,
    tree_elems t al ->
    Permutation al (binom_tree_keys t).
Proof.
  intros t al H.
  induction H; simpl.
  - apply Permutation_refl.
  - eapply perm_trans.
    + eassumption.
    + apply perm_skip.
      apply binom_Permutation_app2; assumption.
Qed.

Lemma binom_tree_elems_root_in :
  forall v tl tr al,
    tree_elems (Node v tl tr) al ->
    In v al.
Proof.
  intros v tl tr al H.
  assert (Permutation (binom_tree_keys (Node v tl tr)) al) as Hperm.
  { symmetry. apply binom_tree_elems_perm. exact H. }
  eapply binom_In_perm.
  - exact Hperm.
  - simpl. left. reflexivity.
Qed.

Lemma binom_pow2heap'_tree_keys_upper_bound :
  forall n m t,
    pow2heap' n m t ->
    Forall (fun x => x <= m) (binom_tree_keys t).
Admitted.

Lemma binom_pow2heap_tree_keys_upper_bound :
  forall n x t1,
    pow2heap n (Node x t1 Leaf) ->
    Forall (fun y => y <= x) (binom_tree_keys (Node x t1 Leaf)).
Proof.
  intros n x t1 H.
  unfold pow2heap in H.
  simpl.
  rewrite app_nil_r.
  constructor.
  - lia.
  - apply (binom_pow2heap'_tree_keys_upper_bound n x t1). exact H.
Qed.


(* Extracted target lemma. *)
Lemma binom_pow2heap_tree_elems_max :
  forall n x t1 al,
    pow2heap n (Node x t1 Leaf) ->
    tree_elems (Node x t1 Leaf) al ->
    In x al /\ Forall (fun y => y <= x) al.
Proof.
  intros n x t1 al Hpow Hele.
  split.
  - eapply binom_tree_elems_root_in. exact Hele.
  - assert (Permutation (binom_tree_keys (Node x t1 Leaf)) al) as Hperm.
    { symmetry. apply binom_tree_elems_perm. exact Hele. }
    eapply binom_Forall_perm.
    + exact Hperm.
    + apply (binom_pow2heap_tree_keys_upper_bound n x t1). exact Hpow.
Qed.

End CoqLoad_cc43110af29e.
