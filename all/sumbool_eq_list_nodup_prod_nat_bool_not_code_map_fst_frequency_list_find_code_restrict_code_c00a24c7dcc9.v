(* Source: extracted_lemmas-gpt/Huffman/Huffman_15_theories_Restrict.v
   Target lemma: rc_find_code_restrict_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c00a24c7dcc9.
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

Lemma rc_find_code_in :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b}) a bits (c : code A),
    NoDup (map fst c) ->
    In (a, bits) c ->
    find_code A_eq_dec a c = bits.
Proof.
  intros A A_eq_dec a bits c Hnodup Hin.
  induction c as [| [b bs] t IH]; simpl in *.
  - contradiction.
  - inversion Hnodup as [| ? ? Hnotin Hnodup_t]; subst.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst.
      destruct (A_eq_dec a a); congruence.
    + destruct (A_eq_dec a b) as [Hab | Hneq].
      * subst. exfalso. apply Hnotin. eapply rc_in_map_fst_pair. exact Hin.
      * apply IH; assumption.
Qed.

Lemma rc_find_code_map_in :
  forall A B (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (l : list (A * B)) (g : A * B -> list bool) x,
    NoDup (map fst l) ->
    In x l ->
    find_code A_eq_dec (fst x) (map (fun y => (fst y, g y)) l) = g x.
Proof.
  intros A B A_eq_dec l g x Hnodup Hin.
  eapply (rc_find_code_in A A_eq_dec (fst x) (g x)
            (map (fun y => (fst y, g y)) l)).
  - rewrite rc_map_fst_pair_map. exact Hnodup.
  - apply in_map_iff.
    exists x. split.
    + destruct x as [a b]. reflexivity.
    + exact Hin.
Qed.

Lemma rc_find_code_restrict_in :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a n,
    NoDup (map fst (frequency_list A_eq_dec m)) ->
    In (a, n) (frequency_list A_eq_dec m) ->
    find_code A_eq_dec a (restrict_code A_eq_dec m c) = find_code A_eq_dec a c.
Proof.
  intros A A_eq_dec m c a n Hnodup Hin.
  unfold restrict_code.
  eapply (rc_find_code_map_in A nat A_eq_dec (frequency_list A_eq_dec m)
            (fun y : A * nat => find_code A_eq_dec (fst y) c) (a, n)); eauto.
Qed.

Lemma rc_find_code_restrict_on_keys :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a,
    NoDup (map fst (frequency_list A_eq_dec m)) ->
    In a (map fst (frequency_list A_eq_dec m)) ->
    find_code A_eq_dec a (restrict_code A_eq_dec m c) = find_code A_eq_dec a c.
Proof.
  intros A A_eq_dec m c a Hnodup Hkey.
  destruct (rc_in_map_fst_exists A nat (frequency_list A_eq_dec m) a Hkey) as [n Hin].
  eapply rc_find_code_restrict_in; eauto.
Qed.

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

Theorem rc_restrict_code_idempotent :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A),
    NoDup (map fst (frequency_list A_eq_dec m)) ->
    restrict_code A_eq_dec m (restrict_code A_eq_dec m c) =
    restrict_code A_eq_dec m c.
Proof.
  intros A A_eq_dec m c Hnodup.
  apply rc_restrict_code_ext_on_keys.
  intros a Hkey.
  apply rc_find_code_restrict_on_keys; assumption.
Qed.


(* Extracted target lemma. *)
Theorem rc_find_code_restrict_idempotent :
  forall A (A_eq_dec : forall a b : A, {a = b} + {a <> b})
         (m : list A) (c : code A) a,
    NoDup (map fst (frequency_list A_eq_dec m)) ->
    find_code A_eq_dec a (restrict_code A_eq_dec m (restrict_code A_eq_dec m c)) =
    find_code A_eq_dec a (restrict_code A_eq_dec m c).
Proof.
  intros A A_eq_dec m c a Hnodup.
  rewrite (rc_restrict_code_idempotent A A_eq_dec m c Hnodup).
  reflexivity.
Qed.

End CoqLoad_c00a24c7dcc9.
