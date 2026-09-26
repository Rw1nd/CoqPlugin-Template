(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: find_max_upper_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_452dd96b7469.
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

Lemma find_max_none_iff :
  forall l : list A, find_max l = None <-> l = [].
Proof.
  destruct l as [|a l]; simpl.
  - split; intro H; reflexivity.
  - split.
    + intro H; exfalso.
      simpl in H.
      destruct (find_max l) as [[n1 b]|] eqn:E.
      * destruct (le_lt_dec n1 (f a)) as [Hle|Hlt]; simpl in H; discriminate H.
      * simpl in H. discriminate H.
    + intro H; inversion H.
Qed.

Lemma find_max_spec :
  forall l n a,
    find_max l = Some (n, a) ->
    In a l /\ n = f a /\ forall x, In x l -> f x <= n.
Proof.
  induction l as [|x l IH]; intros n a H; simpl in H.
  - discriminate.
  - destruct (find_max l) as [[n1 b]|] eqn:E.
    + destruct (le_lt_dec n1 (f x)) as [Hle|Hlt].
      * inversion H; subst.
        specialize (IH _ _ eq_refl).
        destruct IH as [Hb [Hfb Hbound]].
        split.
        -- left. reflexivity.
        -- split.
           ++ reflexivity.
           ++ intros y Hy.
              simpl in Hy.
              destruct Hy as [Hy|Hy].
              ** subst. apply le_n.
              ** eapply Nat.le_trans.
                 --- apply Hbound. exact Hy.
                 --- exact Hle.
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
              ** subst. apply Nat.lt_le_incl. exact Hlt.
              ** apply Hbound. exact Hy.
    + inversion H; subst.
      split.
      * left. reflexivity.
      * split.
        -- reflexivity.
        -- intros y Hy.
           simpl in Hy.
           destruct Hy as [Hy|Hy].
           ++ subst. apply le_n.
           ++ apply (proj1 (find_max_none_iff l)) in E.
              subst l. contradiction.
Qed.


(* Extracted target lemma. *)
Lemma find_max_upper_bound :
  forall l n a x,
    find_max l = Some (n, a) ->
    In x l ->
    f x <= n.
Proof.
  intros l n a x Hmax Hx.
  destruct (find_max_spec l n a Hmax) as [_ [_ Hbound]].
  apply Hbound.
  exact Hx.
Qed.

End FindExtrema.
End CoqLoad_452dd96b7469.
