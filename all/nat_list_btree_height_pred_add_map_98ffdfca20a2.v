(* Source: extracted_lemmas-gpt/Huffman/Huffman_20_theories_HeightPred.v
   Target lemma: height_pred_user_shift
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_98ffdfca20a2.
From Coq Require Import ArithRing.

From Huffman Require Export AuxLib OrderedCover WeightTree Ordered Prod2List.

From Coq Require Import List Lia.

Import ListNotations.

Inductive height_pred {A : Type} :
  nat -> list nat -> list (btree A) -> btree A -> Prop :=
| height_pred_nil :
    forall (n : nat) (t : btree A),
      height_pred n [n] [t] t
| height_pred_node :
    forall
      (n : nat) (ln1 ln2 : list nat) (t1 t2 : btree A)
      (l1 l2 : list (btree A)),
      height_pred (S n) ln1 l1 t1 ->
      height_pred (S n) ln2 l2 t2 ->
      height_pred n (ln1 ++ ln2) (l1 ++ l2) (node t1 t2).


(* Extracted target lemma. *)
Lemma height_pred_user_shift :
  forall (A : Type) (k n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    height_pred (k + n) (map (fun x => k + x) ln) l t.
Proof.
  intros A k n ln l t H.
  induction H as [n t|n ln1 ln2 t1 t2 l1 l2 H1 IH1 H2 IH2]; simpl.
  - constructor.
  - rewrite map_app.
    replace (k + S n) with (S (k + n)) in IH1 by lia.
    replace (k + S n) with (S (k + n)) in IH2 by lia.
    apply height_pred_node; assumption.
Qed.

End CoqLoad_98ffdfca20a2.
