(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: nth_error_map2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_07545a5e9e94.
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


(* Extracted target lemma. *)
Lemma nth_error_map2 :
  forall l1 l2 n a b,
    nth_error l1 n = Some a ->
    nth_error l2 n = Some b ->
    nth_error (map2 l1 l2) n = Some (f a b).
Proof.
  induction l1 as [|x l1 IH]; intros l2 n a b H1 H2.
  - destruct n as [|n]; simpl in H1; discriminate H1.
  - destruct l2 as [|y l2].
    + destruct n as [|n]; simpl in H2; discriminate H2.
    + destruct n as [|n]; simpl in *.
      * inversion H1; inversion H2; subst; reflexivity.
      * apply IH; [exact H1 | exact H2].
Qed.

End Map2Section.
End CoqLoad_07545a5e9e94.
