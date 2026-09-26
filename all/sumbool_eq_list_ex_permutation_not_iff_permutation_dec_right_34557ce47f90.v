(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: Permutation_dec_right_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34557ce47f90.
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

End AllPermutationsSection.

Section PermutationFactsSection.

Variable A : Type.

End PermutationFactsSection.

Section PermutationDecSection.

Variable A : Type.

Parameter Permutation_dec :
  (forall a b : A, {a = b} + {a <> b}) ->
  forall l1 l2 : list A, {Permutation l1 l2} + {~ Permutation l1 l2}.


(* Extracted target lemma. *)
Lemma Permutation_dec_right_iff :
  forall eq_dec l1 l2,
    (exists pf, Permutation_dec eq_dec l1 l2 = right pf) <-> ~ Permutation l1 l2.
Proof.
  intros eq_dec l1 l2.
  split.
  - intros [pf _]. exact pf.
  - intro Hnperm.
    destruct (Permutation_dec eq_dec l1 l2) as [pf|npf].
    + contradiction.
    + exists npf. reflexivity.
Qed.

End PermutationDecSection.
End CoqLoad_34557ce47f90.
