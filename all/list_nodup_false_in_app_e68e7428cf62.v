(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: NoDup_app_disjoint
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e68e7428cf62.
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


(* Extracted target lemma. *)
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

End PBTreeFacts.
End CoqLoad_e68e7428cf62.
