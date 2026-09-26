(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: find_min_value_permutation
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_801bd1d03f11.
From Coq Require Export List Arith.

From Coq Require Import Inverse_Image Wf_nat Sorting.Permutation.

Export ListNotations.

Section FindExtrema.

Variable A : Type.

Variable f : A -> nat.

Fixpoint find_max (l : list A) : option (nat * A) :=
  match l with
  | [] => None
  | a :: l1 =>
      match find_max l1 with
      | None => Some (f a, a)
      | Some (n1, b) =>
          let n2 := f a in
          match le_lt_dec n1 n2 with
          | right _ => Some (n1, b)
          | left _ => Some (n2, a)
          end
      end
  end.

Fixpoint find_min (l : list A) : option (nat * A) :=
  match l with
  | [] => None
  | a :: l1 =>
      match find_min l1 with
      | None => Some (f a, a)
      | Some (n1, b) =>
          let n2 := f a in
          match le_lt_dec n1 n2 with
          | left _ => Some (n1, b)
          | right _ => Some (n2, a)
          end
      end
  end.

Lemma find_min_none_iff :
  forall l : list A, find_min l = None <-> l = [].
Proof.
  destruct l as [|a l]; simpl.
  - split; intro H; reflexivity.
  - split.
    + intro H; exfalso.
      simpl in H.
      destruct (find_min l) as [[n1 b]|] eqn:E.
      * destruct (le_lt_dec n1 (f a)) as [Hle|Hlt]; simpl in H; discriminate H.
      * simpl in H. discriminate H.
    + intro H; inversion H.
Qed.

Lemma find_min_spec :
  forall l n a,
    find_min l = Some (n, a) ->
    In a l /\ n = f a /\ forall x, In x l -> n <= f x.
Proof.
  induction l as [|x l IH]; intros n a H; simpl in H.
  - discriminate.
  - destruct (find_min l) as [[n1 b]|] eqn:E.
    + destruct (le_lt_dec n1 (f x)) as [Hle|Hlt].
      * inversion H; subst.
        specialize (IH _ _ eq_refl).
        destruct IH as [Hb [Hfb Hbound]].
        split.
        -- right. exact Hb.
        -- split.
           ++ exact Hfb.
           ++ intros y Hy.
              simpl in Hy.
              destruct Hy as [Hy|Hy].
              ** subst. exact Hle.
              ** apply Hbound. exact Hy.
      * inversion H; subst.
        specialize (IH _ _ eq_refl).
        destruct IH as [_ [_ Hbound]].
        split.
        -- left. reflexivity.
        -- split.
           ++ reflexivity.
           ++ intros y Hy.
              simpl in Hy.
              destruct Hy as [Hy|Hy].
              ** subst. apply le_n.
              ** apply Nat.lt_le_incl in Hlt.
                eapply Nat.le_trans.
                 --- exact Hlt.
                 --- apply Hbound. exact Hy.
    + inversion H; subst.
      split.
      * left. reflexivity.
      * split.
        -- reflexivity.
        -- intros y Hy.
           simpl in Hy.
           destruct Hy as [Hy|Hy].
           ++ subst. apply le_n.
           ++ apply (proj1 (find_min_none_iff l)) in E.
              subst l. contradiction.
Qed.


(* Extracted target lemma. *)
Lemma find_min_value_permutation :
  forall l1 l2 n1 a1 n2 a2,
    Permutation l1 l2 ->
    find_min l1 = Some (n1, a1) ->
    find_min l2 = Some (n2, a2) ->
    n1 = n2.
Proof.
  intros l1 l2 n1 a1 n2 a2 Hperm H1 H2.
  destruct (find_min_spec l1 n1 a1 H1) as [Hin1 [Hfa1 Hbound1]].
  destruct (find_min_spec l2 n2 a2 H2) as [Hin2 [Hfa2 Hbound2]].
  assert (Hin1' : In a1 l2).
  { eapply Permutation_in.
    - exact Hperm.
    - exact Hin1. }
  assert (Hin2' : In a2 l1).
  { eapply Permutation_in.
    - apply Permutation_sym. exact Hperm.
    - exact Hin2. }
  specialize (Hbound2 a1 Hin1').
  rewrite <- Hfa1 in Hbound2.
  specialize (Hbound1 a2 Hin2').
  rewrite <- Hfa2 in Hbound1.
  apply Nat.le_antisymm; assumption.
Qed.

End FindExtrema.
End CoqLoad_801bd1d03f11.
