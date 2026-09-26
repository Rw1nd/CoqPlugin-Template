(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_restrict_code_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_82abbad59e2f.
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

Lemma rc_in_restrict_code_iff :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a bits,
    In (a, bits) (restrict_code A_eq_dec m c) <->
    exists n, In (a, n) (frequency_list A_eq_dec m) /\ bits = find_code A_eq_dec a c.
Proof.
  intros A A_eq_dec m c a bits.
  unfold restrict_code.
  split.
  - intro Hin.
    apply in_map_iff in Hin.
    destruct Hin as [[a' n] [Heq Hin]].
    simpl in Heq.
    inversion Heq; subst.
    exists n. split.
    + exact Hin.
    + reflexivity.
  - intros [n [Hin Hbits]].
    apply in_map_iff.
    exists (a, n). split.
    + simpl. rewrite Hbits. reflexivity.
    + exact Hin.
Qed.

Lemma rc_in_restrict_code_from_key :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a,
    In a (map fst (frequency_list A_eq_dec m)) ->
    In (a, find_code A_eq_dec a c) (restrict_code A_eq_dec m c).
Proof.
  intros A A_eq_dec m c a Hkey.
  destruct (rc_in_map_fst_exists A nat (frequency_list A_eq_dec m) a Hkey) as [n Hin].
  apply rc_in_restrict_code_iff.
  exists n. split; [exact Hin | reflexivity].
Qed.


(* Extracted target lemma. *)
Lemma rc_restrict_code_complete :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a,
    In a (map fst (frequency_list A_eq_dec m)) ->
    exists bits, In (a, bits) (restrict_code A_eq_dec m c) /\ bits = find_code A_eq_dec a c.
Proof.
  intros A A_eq_dec m c a Hkey.
  exists (find_code A_eq_dec a c).
  split.
  - apply rc_in_restrict_code_from_key. exact Hkey.
  - reflexivity.
Qed.

End CoqLoad_82abbad59e2f.
