(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_find_max_roots_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_04dd64c7704b.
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

Lemma binom_find_max'_ge_current :
  forall current q,
    current <= find_max' current q.
Proof.
  intros current q.
  generalize dependent current.
  induction q as [|t q' IH]; intros current; simpl.
  - lia.
  - destruct t as [x l r|].
    + destruct (x >? current) eqn:E.
      * unfold gtb in E.
        apply Nat.ltb_lt in E.
        pose proof (IH x).
        lia.
      * apply IH.
    + apply IH.
Qed.

Lemma binom_find_max'_roots_spec :
  forall current q,
    In (find_max' current q) (current :: binom_roots q) /\
    Forall (fun x => x <= find_max' current q) (current :: binom_roots q).
Proof.
  intros current q.
  generalize dependent current.
  induction q as [|t q' IH]; intros current; simpl.
  - split.
    + left. reflexivity.
    + constructor; [lia|constructor].
  - destruct t as [x l r|].
    + destruct (x >? current) eqn:E.
      * destruct (IH x) as [Hin Hfor].
        split.
        -- right. exact Hin.
        -- constructor.
           ++ unfold gtb in E.
              apply Nat.ltb_lt in E.
              pose proof (binom_find_max'_ge_current x q').
              lia.
           ++ exact Hfor.
      * destruct (IH current) as [Hin Hfor].
        inversion Hfor as [|? ? Hc Htail]; subst.
        split.
        -- destruct Hin as [Heq|Hin].
           ++ left. exact Heq.
           ++ right. right. exact Hin.
        -- constructor.
           ++ exact Hc.
           ++ constructor.
              ** unfold gtb in E.
                 assert (Hnlt : ~(current < x)).
                 {
                   intro Hlt.
                   assert (Htrue : (current <? x) = true).
                   { apply (proj2 (Nat.ltb_lt current x)); exact Hlt. }
                   rewrite Htrue in E. discriminate.
                 }
                 pose proof (proj1 (Nat.nlt_ge current x) Hnlt) as Hle.
                 lia.
              ** exact Htail.
    + apply IH.
Qed.


(* Extracted target lemma. *)
Lemma binom_find_max_roots_spec :
  forall q m,
    find_max q = Some m ->
    In m (binom_roots q) /\ Forall (fun x => x <= m) (binom_roots q).
Proof.
  induction q as [|t q' IH]; intros m H; simpl in H.
  - discriminate.
  - destruct t as [x l r|].
    + inversion H; subst.
      apply binom_find_max'_roots_spec.
    + apply IH. exact H.
Qed.

End CoqLoad_04dd64c7704b.
