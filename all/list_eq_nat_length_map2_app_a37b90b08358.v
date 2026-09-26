(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: map2_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a37b90b08358.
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
Lemma map2_app :
  forall l1 l1' l2 l2',
    length l1 = length l2 ->
    map2 (l1 ++ l1') (l2 ++ l2') = map2 l1 l2 ++ map2 l1' l2'.
Proof.
  induction l1 as [|a l1 IH]; intros l1' [|b l2] l2' Hlen; simpl in *.
  - reflexivity.
  - discriminate.
  - discriminate.
  - inversion Hlen.
    simpl.
    f_equal.
    apply IH.
    assumption.
Qed.

End Map2Section.
End CoqLoad_a37b90b08358.
