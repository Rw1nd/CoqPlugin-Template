(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_insert_queue_keys_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0d4da3d22c65.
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

Lemma binom_pow2heap_singleton :
  forall x,
    pow2heap 0 (Node x Leaf Leaf).
Proof.
  intros x. unfold pow2heap. simpl. exact I.
Qed.

(*Proof.
  intros i t u Ht Hu.
  destruct t as [x t1 t2|]; simpl in Ht; try contradiction.
  destruct t2; try contradiction.
  destruct u as [y u1 u2|]; simpl in Hu; try contradiction.
  destruct u2; try contradiction.
  simpl.
  destruct (x >? y) eqn:E.
  - apply perm_skip.
    apply binom_Permutation_app_comm.
  - apply binom_Permutation_middle.
Qed.
*)

Lemma binom_carry_queue_keys_perm :
  forall i q t,
    priq' i q ->
    (t = Leaf \/ pow2heap i t) ->
    Permutation (binom_queue_keys (carry q t))
                (binom_tree_keys t ++ binom_queue_keys q).
Admitted.


(* Extracted target lemma. *)
(*Proof.
  intros i q t Hq Ht.
  induction q as [|u q' IH]; simpl in *.
  - destruct t as [z tl tr|]; simpl in *.
    + rewrite app_nil_r. apply Permutation_refl.
    + apply Permutation_refl.
  - destruct u as [x ul ur|]; simpl in Hq.
    + destruct Hq as [[Hu|Hupow] Hq']; [discriminate|].
      destruct t as [z tl tr|]; simpl in *.
      * assert (Htpow : pow2heap i (Node z tl tr)).
        { destruct Ht as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        eapply perm_trans.
        -- apply IH.
           ++ exact Hq'
           ++ right. apply binom_smash_pow2heap; assumption.
        -- eapply perm_trans.
           ++ apply binom_Permutation_app2.
              ** apply binom_smash_tree_keys_perm; assumption.
              ** apply Permutation_refl.
           ++ rewrite app_assoc. apply Permutation_refl.
      * apply Permutation_refl.
    + destruct Hq as [[Hu|Hupow] Hq']; [|contradiction].
      destruct t as [z tl tr|]; simpl in *;
      apply Permutation_refl.
Qed.
*)

Lemma binom_insert_queue_keys_perm :
  forall x q,
    priq q ->
    Permutation (binom_queue_keys (insert x q))
                (x :: binom_queue_keys q).
Proof.
  intros x q Hq.
  unfold insert, priq in *.
  change (Permutation
            (binom_queue_keys (carry q (Node x Leaf Leaf)))
            (binom_tree_keys (Node x Leaf Leaf) ++ binom_queue_keys q)).
  apply (binom_carry_queue_keys_perm 0 q (Node x Leaf Leaf)).
  - exact Hq.
  - right. apply binom_pow2heap_singleton.
Qed.

End CoqLoad_0d4da3d22c65.
