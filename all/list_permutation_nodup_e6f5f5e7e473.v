(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: Permutation_preserves_NoDup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6f5f5e7e473.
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


(* Extracted target lemma. *)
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

End CoqLoad_e6f5f5e7e473.
