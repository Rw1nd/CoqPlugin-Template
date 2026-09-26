(* Source: extracted_lemmas-gpt/compcert/compcert_16_backend_CleanupLabels.v
   Target lemma: cleanup_labels_idem
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7dbf43cba7fb.
From Coq Require Import FSets FSetAVL.

From compcert.lib Require Import Coqlib Ordered.

From compcert.backend Require Import Linear.

Module Labelset := FSetAVL.Make(OrderedPositive).

Definition add_label_branched_to (ls : Labelset.t) (i : instruction) :=
  match i with
  | Lgoto lbl => Labelset.add lbl ls
  | Lcond cond args lbl => Labelset.add lbl ls
  | Ljumptable arg tbl => List.fold_right Labelset.add ls tbl
  | _ => ls
  end.

Definition labels_branched_to (c : code) : Labelset.t :=
  List.fold_left add_label_branched_to c Labelset.empty.

Definition remove_unused (bto : Labelset.t) (i : instruction) (k : code) : code :=
  match i with
  | Llabel lbl => if Labelset.mem lbl bto then i :: k else k
  | _ => i :: k
  end.

Definition remove_unused_labels (bto : Labelset.t) (c : code) : code :=
  list_fold_right (remove_unused bto) c nil.

Definition cleanup_labels (c : code) :=
  remove_unused_labels (labels_branched_to c) c.

Definition transf_function (f : function) : function :=
  mkfunction (fn_sig f) (fn_stacksize f) (cleanup_labels (fn_code f)).

Definition transf_fundef (f : fundef) : fundef :=
  AST.transf_fundef transf_function f.

Definition transf_program (p : program) : program :=
  AST.transform_program transf_fundef p.

Definition branches_to (lbl : label) (i : instruction) : Prop :=
  match i with
  | Lgoto lbl' => lbl = lbl'
  | Lcond _ _ lbl' => lbl = lbl'
  | Ljumptable _ tbl => List.In lbl tbl
  | _ => False
  end.

Definition instruction_kept (bto : Labelset.t) (i : instruction) : bool :=
  match i with
  | Llabel lbl => Labelset.mem lbl bto
  | _ => true
  end.

Lemma in_filter :
  forall (A : Type) (f : A -> bool) l x,
    List.In x (List.filter f l) <-> List.In x l /\ f x = true.
Proof.
  intros A f l.
  induction l as [|a l IH]; intros x; simpl.
  - split; intro H.
    + contradiction.
    + destruct H as [H _]. contradiction.
  - destruct (f a) eqn:Ha.
    + split; intro H.
      * destruct H as [H | H].
        -- subst x. split.
           ++ left; reflexivity.
           ++ exact Ha.
        -- apply IH in H.
           destruct H as [Hin Hf].
           split.
           ++ right; exact Hin.
           ++ exact Hf.
      * destruct H as [[H | H] Hf].
        -- subst x. left; reflexivity.
        -- right. apply IH. split; assumption.
    + split; intro H.
      * apply IH in H.
        destruct H as [Hin Hf].
        split.
        -- right; exact Hin.
        -- exact Hf.
      * destruct H as [[H | H] Hf].
        -- subst x. rewrite Ha in Hf. discriminate.
        -- apply IH. split; assumption.
Qed.

Lemma filter_idem :
  forall (A : Type) (f : A -> bool) l,
    List.filter f (List.filter f l) = List.filter f l.
Proof.
  intros A f l.
  induction l as [|a l IH]; simpl.
  - reflexivity.
  - destruct (f a) eqn:Ha; simpl;
      try (rewrite Ha);
      try (rewrite IH);
      reflexivity.
Qed.

Lemma labelset_in_add :
  forall lbl x ls,
    Labelset.In lbl (Labelset.add x ls) <-> lbl = x \/ Labelset.In lbl ls.
Proof.
  intros lbl x ls.
  split.
  - intro H.
    destruct (peq lbl x) as [Heq | Hneq].
    + left; exact Heq.
    + right. apply Labelset.add_3 with (x := x); auto.
  - intro H.
    destruct H as [H | H].
    + subst lbl. apply Labelset.add_1. reflexivity.
    + apply Labelset.add_2. exact H.
Qed.

Lemma labelset_in_add_list :
  forall tbl ls lbl,
    Labelset.In lbl (List.fold_right Labelset.add ls tbl) <->
    Labelset.In lbl ls \/ List.In lbl tbl.
Proof.
  intros tbl.
  induction tbl as [|a tbl IH]; intros ls lbl; simpl.
  - split; intro H.
    + left; exact H.
    + destruct H as [H | H]; [exact H | contradiction].
  - split; intro H.
    + (* -> *)
      apply
        (proj1
           (labelset_in_add lbl a (List.fold_right Labelset.add ls tbl))) in H.
      destruct H as [Heq | Hin].
      * right; simpl; left; symmetry; exact Heq.
      * apply (proj1 (IH ls lbl)) in Hin.
        destruct Hin as [Hinls | Hintbl].
        -- left; exact Hinls.
        -- right; simpl; right; exact Hintbl.
    + (* <- *)
      destruct H as [Hinls | Hinlist].
      * apply
          (proj2
             (labelset_in_add lbl a (List.fold_right Labelset.add ls tbl))).
        right.
        apply (proj2 (IH ls lbl)).
        left; exact Hinls.
      * simpl in Hinlist.
        destruct Hinlist as [Heq | Hintbl].
        -- apply
             (proj2
                (labelset_in_add lbl a (List.fold_right Labelset.add ls tbl))).
           left; symmetry; exact Heq.
        -- apply
             (proj2
                (labelset_in_add lbl a (List.fold_right Labelset.add ls tbl))).
           right.
           apply (proj2 (IH ls lbl)).
           right; exact Hintbl.
Qed.

Lemma labelset_same_mem :
  forall s1 s2,
    (forall lbl, Labelset.In lbl s1 <-> Labelset.In lbl s2) ->
    forall lbl, Labelset.mem lbl s1 = Labelset.mem lbl s2.
Proof.
  intros s1 s2 H lbl.
  destruct (Labelset.mem lbl s1) eqn:H1;
  destruct (Labelset.mem lbl s2) eqn:H2; auto.
  - apply Labelset.mem_2 in H1.
    apply (proj1 (H lbl)) in H1.
    rewrite (Labelset.mem_1 H1) in H2.
    discriminate.
  - apply Labelset.mem_2 in H2.
    apply (proj2 (H lbl)) in H2.
    rewrite (Labelset.mem_1 H2) in H1.
    discriminate.
Qed.

Lemma instruction_kept_nonlabel_true :
  forall bto i,
    (forall lbl, i <> Llabel lbl) ->
    instruction_kept bto i = true.
Proof.
  intros bto i Hnot.
  destruct i; simpl; auto.
  exfalso. eapply Hnot. reflexivity.
Qed.

Lemma instruction_kept_ext :
  forall b1 b2 i,
    (forall lbl, Labelset.mem lbl b1 = Labelset.mem lbl b2) ->
    instruction_kept b1 i = instruction_kept b2 i.
Proof.
  intros b1 b2 i Hmem.
  destruct i; simpl; auto.
Qed.

Lemma branches_to_not_label :
  forall lbl i,
    branches_to lbl i ->
    forall lbl', i <> Llabel lbl'.
Proof.
  intros lbl i Hbranch lbl'.
  destruct i; simpl in Hbranch; try contradiction; discriminate.
Qed.

Lemma add_label_branched_to_spec :
  forall ls i lbl,
    Labelset.In lbl (add_label_branched_to ls i) <->
    Labelset.In lbl ls \/ branches_to lbl i.
Proof.
  intros ls i lbl.
  destruct i; simpl; try tauto;
    try (rewrite labelset_in_add; tauto).
  rewrite labelset_in_add_list.
  tauto.
Qed.

Lemma labels_branched_to_acc_spec :
  forall c ls lbl,
    Labelset.In lbl (List.fold_left add_label_branched_to c ls) <->
    Labelset.In lbl ls \/ exists i, List.In i c /\ branches_to lbl i.
Proof.
  induction c as [|a c IH]; intros ls lbl; simpl.
  - split; intro H.
    + left; exact H.
    + destruct H as [Hls | Hex].
      * exact Hls.
      * destruct Hex as [i [Hin Hb]].
        inversion Hin.
  - rewrite IH.
    rewrite add_label_branched_to_spec.
    split.
    + intros H.
      destruct H as [[Hls | Ha] | Hc].
      * left; exact Hls.
      * right. exists a. split.
        -- left; reflexivity.
        -- exact Ha.
      * right. destruct Hc as [i [Hin Hb]].
        exists i. split.
        -- right; exact Hin.
        -- exact Hb.
    + intros H.
      destruct H as [Hls | H].
      * left. left. exact Hls.
      * destruct H as [i [[Hi | Hin] Hb]].
        -- subst i. left. right. exact Hb.
        -- right. exists i. split; assumption.
Qed.

Lemma labels_branched_to_spec :
  forall c lbl,
    Labelset.In lbl (labels_branched_to c) <->
    exists i, List.In i c /\ branches_to lbl i.
Proof.
  intros c lbl.
  unfold labels_branched_to.
  rewrite (labels_branched_to_acc_spec c Labelset.empty lbl).
  split.
  - intros [Hempty | H].
    + exfalso. inversion Hempty.
    + exact H.
  - intro H.
    right; exact H.
Qed.

Lemma remove_unused_as_if :
  forall bto i k,
    remove_unused bto i k =
    if instruction_kept bto i then i :: k else k.
Proof.
  intros bto i k.
  destruct i; reflexivity.
Qed.

Lemma remove_unused_labels_cons :
  forall bto i c,
    remove_unused_labels bto (i :: c) =
    remove_unused bto i (remove_unused_labels bto c).
Proof.
  intros bto i c.
  unfold remove_unused_labels.
  intros. rewrite list_fold_right_eq. auto.
Qed.

Lemma remove_unused_labels_filter :
  forall bto c,
    remove_unused_labels bto c = List.filter (instruction_kept bto) c.
Proof.
  intros bto c.
  induction c as [|a c IH]; simpl.
  - reflexivity.
  - rewrite remove_unused_labels_cons.
    rewrite IH.
    rewrite remove_unused_as_if.
    destruct (instruction_kept bto a); reflexivity.
Qed.

Lemma in_remove_unused_labels :
  forall bto c i,
    List.In i (remove_unused_labels bto c) <->
    List.In i c /\ instruction_kept bto i = true.
Proof.
  intros bto c i.
  rewrite remove_unused_labels_filter.
  apply in_filter.
Qed.

Lemma remove_unused_labels_preserves_nonlabel :
  forall bto c i,
    (forall lbl, i <> Llabel lbl) ->
    (List.In i (remove_unused_labels bto c) <-> List.In i c).
Proof.
  intros bto c i Hnot.
  split; intro H.
  - apply in_remove_unused_labels in H.
    tauto.
  - apply in_remove_unused_labels.
    split; auto.
    apply instruction_kept_nonlabel_true.
    exact Hnot.
Qed.

Lemma remove_unused_labels_ext :
  forall b1 b2 c,
    (forall lbl, Labelset.mem lbl b1 = Labelset.mem lbl b2) ->
    remove_unused_labels b1 c = remove_unused_labels b2 c.
Proof.
  intros b1 b2 c Hmem.
  repeat rewrite remove_unused_labels_filter.
  induction c as [|a c IH]; simpl; auto.
  rewrite (instruction_kept_ext b1 b2 a Hmem).
  rewrite IH.
  reflexivity.
Qed.

Lemma remove_unused_labels_idem_fixed :
  forall bto c,
    remove_unused_labels bto (remove_unused_labels bto c) =
    remove_unused_labels bto c.
Proof.
  intros bto c.
  repeat rewrite remove_unused_labels_filter.
  apply filter_idem.
Qed.

Lemma labels_branched_to_remove_unused_labels :
  forall bto c lbl,
    Labelset.In lbl (labels_branched_to (remove_unused_labels bto c)) <->
    Labelset.In lbl (labels_branched_to c).
Proof.
  intros bto c lbl.
  rewrite !labels_branched_to_spec.
  split; intro H.
  - destruct H as [i [Hin Hb]].
    destruct (remove_unused_labels_preserves_nonlabel bto c i (branches_to_not_label lbl i Hb)) as [H1 _].
    exists i. split.
    + apply H1. exact Hin.
    + exact Hb.
  - destruct H as [i [Hin Hb]].
    destruct (remove_unused_labels_preserves_nonlabel bto c i (branches_to_not_label lbl i Hb)) as [_ H2].
    exists i. split.
    + apply H2. exact Hin.
    + exact Hb.
Qed.


(* Extracted target lemma. *)
Lemma cleanup_labels_idem :
  forall c,
    cleanup_labels (cleanup_labels c) = cleanup_labels c.
Proof.
  intro c.
  unfold cleanup_labels at 1 2.
  rewrite (remove_unused_labels_ext
             (labels_branched_to
                (remove_unused_labels (labels_branched_to c) c))
             (labels_branched_to c)
             (remove_unused_labels (labels_branched_to c) c)).
  - apply remove_unused_labels_idem_fixed.
  - apply (labelset_same_mem
             (labels_branched_to
                (remove_unused_labels (labels_branched_to c) c))
             (labels_branched_to c)).
    intro x.
    apply labels_branched_to_remove_unused_labels.
Qed.

End CoqLoad_7dbf43cba7fb.
