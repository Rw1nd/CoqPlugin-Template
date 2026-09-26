(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: NoDup_map_cons_bool
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_53b489220c34.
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


(* Extracted target lemma. *)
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

End PBTreeFacts.
End CoqLoad_53b489220c34.
