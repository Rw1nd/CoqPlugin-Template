(* Source: extracted_lemmas-gpt/compcert/compcert_16_backend_CleanupLabels.v
   Target lemma: cleanup_labels_preserves_branch_instruction
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_837956eb31eb.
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

Lemma instruction_kept_nonlabel_true :
  forall bto i,
    (forall lbl, i <> Llabel lbl) ->
    instruction_kept bto i = true.
Proof.
  intros bto i Hnot.
  destruct i; simpl; auto.
  exfalso. eapply Hnot. reflexivity.
Qed.

Lemma branches_to_not_label :
  forall lbl i,
    branches_to lbl i ->
    forall lbl', i <> Llabel lbl'.
Proof.
  intros lbl i Hbranch lbl'.
  destruct i; simpl in Hbranch; try contradiction; discriminate.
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

Lemma cleanup_labels_nonlabel :
  forall c i,
    (forall lbl, i <> Llabel lbl) ->
    (List.In i (cleanup_labels c) <-> List.In i c).
Proof.
  intros c i Hnot.
  unfold cleanup_labels.
  apply remove_unused_labels_preserves_nonlabel.
  exact Hnot.
Qed.


(* Extracted target lemma. *)
Lemma cleanup_labels_preserves_branch_instruction :
  forall c i lbl,
    List.In i c ->
    branches_to lbl i ->
    List.In i (cleanup_labels c).
Proof.
  intros c i lbl Hin Hb.
  destruct (cleanup_labels_nonlabel c i (branches_to_not_label lbl i Hb)) as [_ Hkeep].
  apply Hkeep.
  exact Hin.
Qed.

End CoqLoad_837956eb31eb.
