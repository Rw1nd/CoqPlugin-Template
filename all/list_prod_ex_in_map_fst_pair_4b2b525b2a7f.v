(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_in_map_fst_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b2b525b2a7f.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Code Frequency ISort UniqueKey PBTree2BTree.

From Coq Require Import List.

Import ListNotations.

Definition restrict_code {A : Type}
  (A_eq_dec : forall a b : A, {a = b} + {a <> b})
  (m : list A) (c : code A) : code A :=
  map (fun x => (fst x, find_code A_eq_dec (fst x) c))
    (frequency_list A_eq_dec m).

Arguments restrict_code [A] A_eq_dec m c.


(* Extracted target lemma. *)
Lemma rc_in_map_fst_exists :
  forall A B (l : list (A * B)) a,
    In a (map fst l) ->
    exists b, In (a, b) l.
Proof.
  intros A B l.
  induction l as [| [a' b'] t IH]; intros a Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst. exists b'. simpl. auto.
    + destruct (IH _ Hin) as [b Hb].
      exists b. simpl. auto.
Qed.

End CoqLoad_4b2b525b2a7f.
