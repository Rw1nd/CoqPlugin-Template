(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_find_code_restrict_not_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5a638758b47e.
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

Lemma rc_map_fst_pair_map :
  forall A B C (l : list (A * B)) (f : A * B -> C),
    map fst (map (fun x => (fst x, f x)) l) = map fst l.
Proof.
  intros A B C l f.
  induction l as [| [a b] t IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma rc_find_code_not_in :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b}) (c : code A) a,
    ~ In a (map fst c) ->
    find_code A_eq_dec a c = [].
Proof.
  intros A A_eq_dec c.
  induction c as [| [b bits] t IH]; intros a Hnotin; simpl in *.
  - reflexivity.
  - destruct (A_eq_dec a b) as [Heq | Hneq].
    + subst. exfalso. apply Hnotin. simpl. auto.
    + apply IH. intro Hin. apply Hnotin. simpl. auto.
Qed.

Lemma rc_find_code_map_not_in :
  forall A B (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (l : list (A * B)) (g : A * B -> list bool) a,
    ~ In a (map fst l) ->
    find_code A_eq_dec a (map (fun x => (fst x, g x)) l) = [].
Proof.
  intros A B A_eq_dec l g a Hnotin.
  apply rc_find_code_not_in.
  rewrite rc_map_fst_pair_map.
  exact Hnotin.
Qed.


(* Extracted target lemma. *)
Lemma rc_find_code_restrict_not_in :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a,
    ~ In a (map fst (frequency_list A_eq_dec m)) ->
    find_code A_eq_dec a (restrict_code A_eq_dec m c) = [].
Proof.
  intros A A_eq_dec m c a Hnotin.
  unfold restrict_code.
  eapply (rc_find_code_map_not_in A nat A_eq_dec (frequency_list A_eq_dec m)
            (fun y : A * nat => find_code A_eq_dec (fst y) c) a).
  exact Hnotin.
Qed.

End CoqLoad_5a638758b47e.
