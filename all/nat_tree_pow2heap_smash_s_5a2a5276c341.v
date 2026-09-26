(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_smash_pow2heap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5a2a5276c341.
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


(* Extracted target lemma. *)
Lemma binom_smash_pow2heap :
  forall i t u,
    pow2heap i t ->
    pow2heap i u ->
    pow2heap (S i) (smash t u).
Proof.
  intros i t u Ht Hu.
  destruct t as [x t1 t2|]; simpl in Ht; try contradiction.
  destruct t2; try contradiction.
  destruct u as [y u1 u2|]; simpl in Hu; try contradiction.
  destruct u2; try contradiction.
  unfold pow2heap. simpl.
  destruct (x >? y) eqn:E.
  - repeat split; try assumption.
    unfold gtb in E.
    apply Nat.ltb_lt in E.
    lia.
  - repeat split; try assumption.
    unfold gtb in E.
    assert (Hnlt : ~(y < x)).
    {
      intro Hlt.
      assert (Hytrue : (y <? x) = true).
      { apply (proj2 (Nat.ltb_lt y x)); exact Hlt. }
      rewrite Hytrue in E. discriminate.
    }
    pose proof (proj1 (Nat.nlt_ge y x) Hnlt) as Hle.
    lia.
Qed.

End CoqLoad_5a2a5276c341.
