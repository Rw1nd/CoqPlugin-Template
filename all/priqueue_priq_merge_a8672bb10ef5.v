(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_merge_priq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a8672bb10ef5.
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

Lemma binom_join_priq :
  forall i p q c,
    priq' i p ->
    priq' i q ->
    (c = Leaf \/ pow2heap i c) ->
    priq' i (join p q c).
Admitted.


(* Extracted target lemma. *)
(*Proof.
  intros i p q c Hp Hq Hc.
  induction p as [|p1 p' IHp]; simpl.
  - simpl. apply binom_carry_priq; assumption.
  - destruct q as [|q1 q']; simpl.
    + assert (priq' i (carry (p1 :: p') c)) as Hcarry
        by (apply (binom_carry_priq i (p1 :: p') c); [exact Hp | exact Hc]);
      simpl in Hcarry;
      destruct p1 as [x pl pr|]; simpl in Hcarry;
      exact Hcarry.
    + destruct Hp as [Hphead Hptail].
      destruct Hq as [Hqhead Hqtail].
      destruct p1 as [x pl pr|];
      destruct q1 as [y ql qr|];
      destruct c as [z cl cr|]; simpl in *.
      * assert (Hppow : pow2heap i (Node x pl pr)).
        { destruct Hphead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        assert (Hqpow : pow2heap i (Node y ql qr)).
        { destruct Hqhead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        assert (Hcpow : pow2heap i (Node z cl cr)).
        { destruct Hc as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        split.
        -- exact Hc.
        -- apply IHp; try assumption.
           right. apply binom_smash_pow2heap; assumption.
      * assert (Hppow : pow2heap i (Node x pl pr)).
        { destruct Hphead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        assert (Hqpow : pow2heap i (Node y ql qr)).
        { destruct Hqhead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        split.
        -- left. reflexivity.
        -- apply IHp; try assumption.
           right. apply binom_smash_pow2heap; assumption.
      * assert (Hppow : pow2heap i (Node x pl pr)).
        { destruct Hphead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        assert (Hcpow : pow2heap i (Node z cl cr)).
        { destruct Hc as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        split.
        -- left. reflexivity.
        -- apply IHp; try assumption.
           right. apply binom_smash_pow2heap; assumption.
      * assert (Hppow : pow2heap i (Node x pl pr)).
        { destruct Hphead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        split.
        -- right. exact Hppow.
        -- apply IHp; try assumption.
           left. reflexivity.
      * assert (Hqpow : pow2heap i (Node y ql qr)).
        { destruct Hqhead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        assert (Hcpow : pow2heap i (Node z cl cr)).
        { destruct Hc as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        split.
        -- left. reflexivity.
        -- apply IHp; try assumption.
           right. apply binom_smash_pow2heap; assumption.
      * assert (Hqpow : pow2heap i (Node y ql qr)).
        { destruct Hqhead as [Hbad|Hpow]; [discriminate|exact Hpow]. }
        split.
        -- right. exact Hqpow.
        -- apply IHp; try assumption.
           left. reflexivity.
      * split.
        -- exact Hc.
        -- apply IHp; try assumption.
           left. reflexivity.
      * split.
        -- left. reflexivity.
        -- apply IHp; try assumption.
           left. reflexivity.
Qed.
*)

Lemma binom_merge_priq :
  forall p q,
    priq p ->
    priq q ->
    priq (merge p q).
Proof.
  intros p q Hp Hq.
  unfold merge, priq in *.
  apply binom_join_priq; try assumption.
  left. reflexivity.
Qed.

End CoqLoad_a8672bb10ef5.
