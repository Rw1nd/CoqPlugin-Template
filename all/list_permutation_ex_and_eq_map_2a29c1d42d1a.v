(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_permutation_map_reorder_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2a29c1d42d1a.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Lemma ai_perm_move_to_front :
  forall {X : Type} (x : X) (l1 l2 : list X),
    Permutation (l1 ++ x :: l2) (x :: l1 ++ l2).
Proof.
  intros X x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - apply Permutation_refl.
  - eapply perm_trans.
    + apply perm_skip. apply IH.
    + apply perm_swap.
Qed.


(* Extracted target lemma. *)
Lemma ai_permutation_map_reorder_exists :
  forall {X Y : Type} (g : X -> Y) (l1 l2 : list X),
    Permutation (map g l1) (map g l2) ->
    exists l2', Permutation l2 l2' /\ map g l2' = map g l1.
Proof.
  intros X Y g l1.
  induction l1 as [|x xs IH]; intros l2 Hperm.
  - destruct l2 as [|y l2].
    + exists []; split.
      * apply Permutation_refl.
      * reflexivity.
    + exfalso.
      pose proof (Permutation_length Hperm) as Hlen.
      simpl in Hlen.
      discriminate.
  - assert (Hin : In (g x) (map g l2)).
    { eapply Permutation_in.
      - exact Hperm.
      - simpl. left. reflexivity. }
    apply in_map_iff in Hin.
    destruct Hin as [y [Hy Hin]].
    apply in_split in Hin.
    destruct Hin as [l2a [l2b Hl2]].
    rewrite Hl2 in Hperm.
    rewrite map_app in Hperm.
    simpl in Hperm.
    rewrite Hy in Hperm.
    assert (Hfront :
      Permutation (g x :: map g xs) (g x :: map g (l2a ++ l2b))).
    {
      eapply perm_trans.
      - exact Hperm.
      - rewrite map_app.
        apply ai_perm_move_to_front.
    }
    apply Permutation_cons_inv in Hfront.
    destruct (IH (l2a ++ l2b) Hfront) as [l2' [Hperm2 Hmap2]].
    exists (y :: l2').
    split.
    + rewrite Hl2.
      eapply perm_trans.
      * apply ai_perm_move_to_front.
      * apply perm_skip. exact Hperm2.
    + simpl.
      rewrite Hmap2.
      now rewrite Hy.
Qed.

End CoqLoad_2a29c1d42d1a.
