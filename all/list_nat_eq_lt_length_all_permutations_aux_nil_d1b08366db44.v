(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: all_permutations_aux_too_long
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d1b08366db44.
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

End FindExtrema.

Section Map2Section.

Variables A B C : Type.

Variable f : A -> B -> C.

Fixpoint map2 (l1 : list A) : list B -> list C :=
  fun l2 =>
  match l1 with
  | [] => []
  | a :: l3 =>
      match l2 with
      | [] => []
      | b :: l4 => f a b :: map2 l3 l4
      end
  end.

End Map2Section.

Section ListLengthInductionSection.

Variable A : Type.

Definition list_length_induction
  (P : list A -> Type)
  (rec : forall l1 : list A,
           (forall l2 : list A, length l2 < length l1 -> P l2) -> P l1)
  (l : list A) : P l :=
  @well_founded_induction_type
    (list A)
    (fun x y : list A => length x < length y)
    (wf_inverse_image (list A) nat lt (@length A) lt_wf)
    P rec l.

End ListLengthInductionSection.

Section SplitOneSection.

Variable A : Type.

Fixpoint split_one (l : list A) : list (A * list A) :=
  match l with
  | [] => []
  | a :: l1 =>
      (a, l1)
      :: map (fun p : A * list A => (fst p, a :: snd p)) (split_one l1)
  end.

Lemma split_one_perm :
  forall l x r,
    In (x, r) (split_one l) ->
    Permutation l (x :: r).
Proof.
  induction l as [|a l IH]; intros x r H; simpl in H.
  - contradiction.
  - destruct H as [H|H].
    + inversion H; subst. apply Permutation_refl.
    + apply in_map_iff in H.
      destruct H as [[y s] [Hpair Hin]].
      simpl in Hpair.
      inversion Hpair; subst.
      specialize (IH _ _ Hin).
      eapply Permutation_trans.
      * apply perm_skip. exact IH.
      * apply perm_swap.
Qed.

End SplitOneSection.

Section AllPermutationsSection.

Variable A : Type.

Fixpoint all_permutations_aux (l : list A) (n : nat) {struct n} : list (list A) :=
  match n with
  | O => [[]]
  | S n1 =>
      List.flat_map
        (fun p : A * list A =>
           map (cons (fst p)) (all_permutations_aux (snd p) n1))
        (@split_one A l)
  end.

Definition all_permutations (l : list A) := all_permutations_aux l (length l).

Lemma all_permutations_aux_length :
  forall l n p,
    In p (all_permutations_aux l n) ->
    length p = n.
Proof.
  intros l n p H.
  revert l p H.
  induction n as [|n IH]; intros l p H.
  - simpl in H.
    destruct H as [H|H].
    + subst. reflexivity.
    + contradiction.
  - simpl in H.
    apply in_flat_map in H.
    destruct H as [pr [Hpr Hmap]].
    destruct pr as [x r].
    apply in_map_iff in Hmap.
    destruct Hmap as [q [Hp Hq]].
    subst p.
    simpl.
    f_equal.
    apply IH with (l := r).
    exact Hq.
Qed.

Lemma all_permutations_aux_sound :
  forall l n p,
    In p (all_permutations_aux l n) ->
    exists r, Permutation l (p ++ r).
Proof.
  intros l n p H.
  revert l p H.
  induction n as [|n IH]; intros l p H.
  - simpl in H.
    destruct H as [H|H].
    + subst.
      exists l.
      simpl.
      apply Permutation_refl.
    + contradiction.
  - simpl in H.
    apply in_flat_map in H.
    destruct H as [pr [Hpr Hmap]].
    destruct pr as [x r0].
    apply in_map_iff in Hmap.
    destruct Hmap as [q [Hp Hq]].
    subst p.
    destruct (IH r0 q Hq) as [r Hperm].
    exists r.
    eapply Permutation_trans.
    + apply split_one_perm.
      exact Hpr.
    + simpl.
      apply perm_skip.
      exact Hperm.
Qed.

Lemma all_permutations_aux_le_length :
  forall l n p,
    In p (all_permutations_aux l n) ->
    n <= length l.
Proof.
  intros l n p H.
  destruct (all_permutations_aux_sound l n p H) as [r Hperm].
  pose proof (Permutation_length Hperm) as Hlen.
  rewrite app_length in Hlen.
  rewrite (all_permutations_aux_length l n p H) in Hlen.
  rewrite Hlen.
  apply Nat.le_add_r.
Qed.


(* Extracted target lemma. *)
Lemma all_permutations_aux_too_long :
  forall l n,
    length l < n ->
    all_permutations_aux l n = [].
Proof.
  intros l n Hlt.
  destruct (all_permutations_aux l n) as [|p ps] eqn:E.
  - reflexivity.
  - exfalso.
    assert (In p (all_permutations_aux l n)).
    { rewrite E. simpl. left. reflexivity. }
    pose proof (all_permutations_aux_le_length l n p H) as Hle.
    assert (Hcontra : length l < length l).
    { eapply Nat.lt_le_trans; eassumption. }
    exact (Nat.lt_irrefl _ Hcontra).
Qed.

End AllPermutationsSection.
End CoqLoad_d1b08366db44.
