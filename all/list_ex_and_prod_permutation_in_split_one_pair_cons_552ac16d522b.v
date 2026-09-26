(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: split_one_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_552ac16d522b.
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

Lemma split_one_exact :
  forall l1 x l2,
    In (x, l1 ++ l2) (split_one (l1 ++ x :: l2)).
Proof.
  induction l1 as [|a l1 IH]; intros x l2; simpl.
  - left. reflexivity.
  - right.
    apply in_map_iff.
    exists (x, l1 ++ l2).
    split.
    + cbn. reflexivity.
    + exact (IH x l2).
Qed.


(* Extracted target lemma. *)
Lemma split_one_complete :
  forall l x,
    In x l ->
    exists r, In (x, r) (split_one l) /\ Permutation l (x :: r).
Proof.
  intros l x Hin.
  apply in_split in Hin.
  destruct Hin as [l1 [l2 Hl]].
  subst l.
  exists (l1 ++ l2).
  split.
  - apply split_one_exact.
  - apply split_one_perm.
    apply split_one_exact.
Qed.

End SplitOneSection.
End CoqLoad_552ac16d522b.
