(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_insert_correct
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_498cddbdfc95.
From Coq Require Import List Sorting.Permutation.

From Huffman Require Import Ordered.

Import ListNotations.

Fixpoint insert (A : Set) (order_fun : A -> A -> bool) (a : A) (l : list A) : list A :=
  match l with
  | [] => [a]
  | b :: l' =>
      if order_fun a b then a :: b :: l' else b :: insert A order_fun a l'
  end.

Fixpoint isort (A : Set) (order_fun : A -> A -> bool) (l : list A) : list A :=
  match l with
  | [] => []
  | b :: l' => insert A order_fun b (isort A order_fun l')
  end.

Section BasicProperties.

Context {A : Set}.

Variable order_fun : A -> A -> bool.

Lemma user_insert_length :
  forall a l, length (@insert A order_fun a l) = S (length l).
Proof.
  intros a l.
  induction l as [|b l IH]; simpl.
  - reflexivity.
  - destruct (order_fun a b); simpl.
    + reflexivity.
    + rewrite IH.
      reflexivity.
Qed.

Lemma user_in_insert_iff :
  forall x a l, In x (@insert A order_fun a l) <-> a = x \/ In x l.
Proof.
  intros x a l.
  induction l as [|b l IH]; simpl.
  - split; intro H.
    + destruct H as [H | H].
      * left; exact H.
      * contradiction.
    + destruct H as [H | H].
      * left; exact H.
      * contradiction.
  - destruct (order_fun a b) eqn:Hcmp.
    + split; intro H.
      * destruct H as [H | [H | H]].
        -- left; exact H.
        -- right; left; exact H.
        -- right; right; exact H.
      * destruct H as [H | [H | H]].
        -- left; exact H.
        -- right; left; exact H.
        -- right; right; exact H.
    + split; intro H.
      * destruct H as [H | H].
        -- right; left; exact H.
        -- apply IH in H.
           destruct H as [H | H].
           ++ left; exact H.
           ++ right; right; exact H.
      * destruct H as [H | [H | H]].
        -- right.
           apply IH.
           left; exact H.
        -- left; exact H.
        -- right.
           apply IH.
           right; exact H.
Qed.

Lemma user_insert_perm :
  forall a l, Permutation (@insert A order_fun a l) (a :: l).
Proof.
  intros a l.
  induction l as [|b l IH]; simpl.
  - apply Permutation_refl.
  - destruct (order_fun a b) eqn:Hcmp.
    + apply Permutation_refl.
    + eapply Permutation_trans.
      * apply perm_skip.
        exact IH.
      * apply perm_swap.
Qed.

Lemma user_Forall_insert :
  forall (P : A -> Prop) a l,
    P a ->
    Forall P l ->
    Forall P (@insert A order_fun a l).
Proof.
  intros P a l Ha Hl.
  induction Hl; simpl.
  - constructor.
    + exact Ha.
    + constructor.
  - destruct (order_fun a x) eqn:Hcmp.
    + constructor.
      * exact Ha.
      * constructor.
        -- exact H.
        -- exact Hl.
    + constructor.
      * exact H.
      * exact IHHl.
Qed.

End BasicProperties.

Section SortedDefinition.

Context {A : Set}.

Variable leA : A -> A -> Prop.

Inductive user_Sorted_rel : list A -> Prop :=
| user_Sorted_rel_nil : user_Sorted_rel []
| user_Sorted_rel_cons :
    forall x l,
      Forall (leA x) l ->
      user_Sorted_rel l ->
      user_Sorted_rel (x :: l).

End SortedDefinition.

Arguments user_Sorted_rel {A} leA _.

Arguments user_Sorted_rel_nil {A leA}.

Arguments user_Sorted_rel_cons {A leA} x l _ _.

Section SortedProperties.

Context {A : Set}.

Variable leA : A -> A -> Prop.

Variable order_fun : A -> A -> bool.

Hypothesis order_fun_true :
  forall x y, order_fun x y = true -> leA x y.

Hypothesis order_fun_false :
  forall x y, order_fun x y = false -> leA y x.

Hypothesis leA_refl :
  forall x, leA x x.

Hypothesis leA_trans :
  forall x y z, leA x y -> leA y z -> leA x z.

Lemma user_Forall_leA_trans :
  forall a b l,
    leA a b ->
    Forall (leA b) l ->
    Forall (leA a) l.
Proof.
  intros a b l Hab Hfor.
  induction Hfor.
  - constructor.
  - constructor.
    + eapply leA_trans.
      * exact Hab.
      * exact H.
    + exact IHHfor.
Qed.

Lemma user_insert_preserves_sorted :
  forall a l,
    user_Sorted_rel leA l ->
    user_Sorted_rel leA (@insert A order_fun a l).
Proof.
  intros a l Hsorted.
  induction Hsorted as [|b l Hbl Hsorted IH]; simpl.
  - apply user_Sorted_rel_cons.
    + constructor.
    + apply user_Sorted_rel_nil.
  - destruct (order_fun a b) eqn:Hcmp.
    + apply user_Sorted_rel_cons.
      * constructor.
        -- apply order_fun_true.
           exact Hcmp.
        -- apply user_Forall_leA_trans with (b := b).
           ++ apply order_fun_true.
              exact Hcmp.
           ++ exact Hbl.
      * apply user_Sorted_rel_cons.
        -- exact Hbl.
        -- exact Hsorted.
    + apply user_Sorted_rel_cons.
      * apply (@user_Forall_insert A order_fun (fun y => leA b y) a l).
        -- apply order_fun_false.
           exact Hcmp.
        -- exact Hbl.
      * exact IH.
Qed.


(* Extracted target lemma. *)
Theorem user_insert_correct :
  forall a l,
    user_Sorted_rel leA l ->
    user_Sorted_rel leA (@insert A order_fun a l) /\
    Permutation (@insert A order_fun a l) (a :: l) /\
    length (@insert A order_fun a l) = S (length l) /\
    (forall x, In x (@insert A order_fun a l) <-> a = x \/ In x l).
Proof.
  intros a l Hsorted.
  split.
  - apply user_insert_preserves_sorted.
    exact Hsorted.
  - split.
    + apply (@user_insert_perm A order_fun a l).
    + split.
      * apply (@user_insert_length A order_fun a l).
      * intro x.
        apply (user_in_insert_iff order_fun x a l).
Qed.

End SortedProperties.
End CoqLoad_498cddbdfc95.
