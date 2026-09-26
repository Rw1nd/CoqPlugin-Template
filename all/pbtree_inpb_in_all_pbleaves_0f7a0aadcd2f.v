(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: inpb_all_pbleaves_incl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f7a0aadcd2f.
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
Lemma inpb_all_pbleaves_incl :
  forall s t : pbtree A,
    inpb s t -> forall a : A, In a (all_pbleaves s) -> In a (all_pbleaves t).
Proof.
  intros s t H.
  induction H; intros a Ha; simpl in *.
  - exact Ha.
  - apply IHinpb.
    exact Ha.
  - apply IHinpb.
    exact Ha.
  - apply in_or_app.
    left.
    apply IHinpb.
    exact Ha.
  - apply in_or_app.
    right.
    apply IHinpb.
    exact Ha.
Qed.

End PBTreeFacts.
End CoqLoad_0f7a0aadcd2f.
