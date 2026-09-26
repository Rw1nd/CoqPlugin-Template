(* Source: extracted_lemmas-gpt/Huffman/Huffman_8_theories_Weight.v
   Target lemma: huff_weight_restrict_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6130d53dbe26.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Code Frequency ISort UniqueKey.

From Coq Require Import Lists.List Arith Lia Bool.

Import ListNotations.

Section HuffmanFacts.

Variable A : Type.

Variable A_eq_dec : forall a b : A, {a = b} + {a <> b}.

Definition weight (m : list A) (c : code A) : nat :=
  length (encode A_eq_dec c m).

Definition restrict_code (m : list A) (c : code A) : code A :=
  map (fun x => (fst x, find_code A_eq_dec (fst x) c))
      (frequency_list A_eq_dec m).

Lemma huff_find_code_map_nodup_pair :
  forall (B : Type) (f : A -> list bool) (l : list (A * B)) a x,
    NoDup (map fst l) ->
    In (a, x) l ->
    find_code A_eq_dec a (map (fun p => (fst p, f (fst p))) l) = f a.
Proof.
  intros B f l.
  induction l as [| [b y] l IH]; intros a x Hnodup Hin.
  - inversion Hin.
  - inversion Hnodup as [| ? ? Hnotin Hnodup']; subst.
    simpl in Hin.
    destruct Hin as [Hin | Hin].
    + inversion Hin; subst.
      simpl.
      destruct (A_eq_dec a a) as [H | H].
      * reflexivity.
      * exfalso. apply H. reflexivity.
    + simpl.
      destruct (A_eq_dec a b) as [Heq | Hneq].
      * subst a.
        exfalso.
        apply Hnotin.
        apply in_map_iff.
        exists (b, x).
        split; [reflexivity | exact Hin].
      * apply (IH a x).
        -- exact Hnodup'.
        -- exact Hin.
Qed.

Lemma huff_find_code_map_nodup_key :
  forall (B : Type) (f : A -> list bool) (l : list (A * B)) a,
    NoDup (map fst l) ->
    In a (map fst l) ->
    find_code A_eq_dec a (map (fun p => (fst p, f (fst p))) l) = f a.
Proof.
  intros B f l a Hnodup HIn.
  apply in_map_iff in HIn.
  destruct HIn as [[a' x] [Ha Hin]].
  simpl in Ha.
  subst a'.
  eapply huff_find_code_map_nodup_pair; eauto.
Qed.

Lemma huff_find_code_restrict_code_key :
  forall m c a,
    NoDup (map fst (frequency_list A_eq_dec m)) ->
    In a (map fst (frequency_list A_eq_dec m)) ->
    find_code A_eq_dec a (restrict_code m c) = find_code A_eq_dec a c.
Proof.
  intros m c a Hnodup Hin.
  unfold restrict_code.
  apply (huff_find_code_map_nodup_key nat (fun a0 => find_code A_eq_dec a0 c)
                                       (frequency_list A_eq_dec m) a);
    [exact Hnodup | exact Hin].
Qed.

Lemma huff_encode_extensional :
  forall c1 c2 m,
    (forall a, In a m -> find_code A_eq_dec a c1 = find_code A_eq_dec a c2) ->
    encode A_eq_dec c1 m = encode A_eq_dec c2 m.
Proof.
  intros c1 c2 m.
  induction m as [| a m IH]; intros Hext; simpl.
  - reflexivity.
  - rewrite Hext.
    + rewrite IH.
      * reflexivity.
      * intros b Hb.
        apply Hext.
        right.
        exact Hb.
    + left.
      reflexivity.
Qed.

Lemma huff_weight_extensional :
  forall m c1 c2,
    (forall a, In a m -> find_code A_eq_dec a c1 = find_code A_eq_dec a c2) ->
    weight m c1 = weight m c2.
Proof.
  intros m c1 c2 Hext.
  unfold weight.
  rewrite (huff_encode_extensional c1 c2 m Hext).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem huff_weight_restrict_code :
  forall m c,
    NoDup (map fst (frequency_list A_eq_dec m)) ->
    (forall a, In a m -> In a (map fst (frequency_list A_eq_dec m))) ->
    weight m (restrict_code m c) = weight m c.
Proof.
  intros m c Hnodup Hsupp.
  apply huff_weight_extensional.
  intros a Ha.
  apply huff_find_code_restrict_code_key.
  - exact Hnodup.
  - apply Hsupp.
    exact Ha.
Qed.

End HuffmanFacts.
End CoqLoad_6130d53dbe26.
