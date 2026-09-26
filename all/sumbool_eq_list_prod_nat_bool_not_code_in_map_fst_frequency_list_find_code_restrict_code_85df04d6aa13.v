(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_restrict_code_ext_on_keys
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85df04d6aa13.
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

Lemma rc_in_map_fst_pair :
  forall A B (l : list (A * B)) a b,
    In (a, b) l ->
    In a (map fst l).
Proof.
  intros A B l.
  induction l as [| [a' b'] t IH]; intros a b Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst. simpl. auto.
    + simpl. right. apply (IH a b). exact Hin.
Qed.


(* Extracted target lemma. *)
Lemma rc_restrict_code_ext_on_keys :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c1 c2 : code A),
    (forall a, In a (map fst (frequency_list A_eq_dec m)) ->
               find_code A_eq_dec a c1 = find_code A_eq_dec a c2) ->
    restrict_code A_eq_dec m c1 = restrict_code A_eq_dec m c2.
Proof.
  intros A A_eq_dec m c1 c2 Hext.
  unfold restrict_code.
  apply map_ext_in.
  intros [a n] Hin.
  simpl.
  rewrite Hext.
  - reflexivity.
  - eapply rc_in_map_fst_pair. exact Hin.
Qed.

End CoqLoad_85df04d6aa13.
