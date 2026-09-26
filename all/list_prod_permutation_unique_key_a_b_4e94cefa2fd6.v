(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_permutation
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4e94cefa2fd6.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export AuxLib.

From Coq Require Import Lists.List.

Import ListNotations.

Parameter A : Type.

Parameter B : Type.

Inductive unique_key : list (A * B) -> Prop :=
  | unique_key_nil : unique_key []
  | unique_key_cons :
      forall (a : A) (b : B) l,
      (forall b : B, ~ In (a, b) l) ->
      unique_key l -> unique_key ((a, b) :: l).

Definition key_in (a : A) (l : list (A * B)) : Prop :=
  exists b : B, In (a, b) l.

Definition disjoint_keys (l1 l2 : list (A * B)) : Prop :=
  forall a b1 b2, In (a, b1) l1 -> In (a, b2) l2 -> False.

Lemma unique_key_NoDup_fst :
  forall l,
    unique_key l ->
    NoDup (map fst l).
Proof.
  intros l Huniq.
  induction Huniq.
  - simpl.
    constructor.
  - simpl.
    constructor.
    + intro Hin.
      apply in_map_iff in Hin.
      destruct Hin as [[a' b'] [Heq Hin]].
      simpl in Heq.
      subst a'.
      apply (H b').
      exact Hin.
    + exact IHHuniq.
Qed.

Lemma NoDup_fst_unique_key :
  forall l,
    NoDup (map fst l) ->
    unique_key l.
Proof.
  induction l as [| [a b] l IH]; intro H.
  - constructor.
  - simpl in H.
    inversion H as [| x xs Hnot Hnodup]; subst.
    constructor.
    + intros b' Hin.
      apply Hnot.
      change a with (fst (a, b')).
      apply in_map.
      exact Hin.
    + apply IH.
      exact Hnodup.
Qed.

Lemma Permutation_preserves_NoDup :
  forall (X : Type) (l l' : list X),
    Permutation l l' ->
    NoDup l ->
    NoDup l'.
Proof.
  intros X l l' Hperm.
  induction Hperm; intro Hnodup.
  - exact Hnodup.
  - inversion Hnodup as [| x0 l0 Hnot Hnodup']; subst.
    constructor.
    + intro Hin.
      apply Hnot.
      eapply Permutation_in.
      * apply Permutation_sym.
        exact Hperm.
      * exact Hin.
    + apply IHHperm.
      exact Hnodup'.
  - inversion Hnodup as [| y0 l0 Hnoty Hnodup_xl]; subst.
    inversion Hnodup_xl as [| x0 l1 Hnotx Hnodupl]; subst.
    constructor.
    + intro Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      * apply Hnoty.
        left.
        symmetry.
        exact Heq.
      * apply Hnotx.
        exact Hin.
    + constructor.
      * intro Hin.
        apply Hnoty.
        right.
        exact Hin.
      * exact Hnodupl.
  - apply IHHperm2.
    apply IHHperm1.
    exact Hnodup.
Qed.

Lemma Permutation_map_fst :
  forall l l' : list (A * B),
    Permutation l l' ->
    Permutation (map fst l) (map fst l').
Proof.
  intros l l' Hperm.
  induction Hperm; simpl.
  - constructor.
  - constructor.
    exact IHHperm.
  - apply perm_swap.
  - eapply Permutation_trans.
    + exact IHHperm1.
    + exact IHHperm2.
Qed.


(* Extracted target lemma. *)
Lemma unique_key_permutation :
  forall l l',
    Permutation l l' ->
    unique_key l ->
    unique_key l'.
Proof.
  intros l l' Hperm Huniq.
  apply NoDup_fst_unique_key.
  eapply Permutation_preserves_NoDup.
  - apply Permutation_map_fst.
    exact Hperm.
  - apply unique_key_NoDup_fst.
    exact Huniq.
Qed.

End CoqLoad_4e94cefa2fd6.
