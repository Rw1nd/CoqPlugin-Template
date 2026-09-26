(* Source: extracted_lemmas-gpt/Huffman/Huffman_2_theories_AuxLib.v
   Target lemma: find_max_some_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9839c4dc36a3.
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


(* Extracted target lemma. *)
Lemma find_max_some_exists :
  forall l : list A,
    l <> [] -> exists n a, find_max l = Some (n, a).
Proof.
  intros l Hne.
  destruct (find_max l) as [[n a]|] eqn:E.
  - eauto.
  - exfalso.
    apply Hne.
    apply (proj1 (find_max_none_iff l)).
    exact E.
Qed.

End FindExtrema.
End CoqLoad_9839c4dc36a3.
