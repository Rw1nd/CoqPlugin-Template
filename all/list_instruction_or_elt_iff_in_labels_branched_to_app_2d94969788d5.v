(* Source: extracted_lemmas-gpt/compcert/compcert_16_backend_CleanupLabels.v
   Target lemma: labels_branched_to_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2d94969788d5.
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

Lemma in_app_iff_local :
  forall (A : Type) (x : A) l1 l2,
    List.In x (l1 ++ l2) <-> List.In x l1 \/ List.In x l2.
Proof.
  intros A x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - split; intro H.
    + right; exact H.
    + destruct H as [H | H].
      * contradiction.
      * exact H.
  - split; intro H.
    + destruct H as [H | H].
      * left; left; exact H.
      * apply IH in H.
        destruct H as [H | H].
        -- left; right; exact H.
        -- right; exact H.
    + destruct H as [[H | H] | H].
      * left; exact H.
      * right; apply IH; left; exact H.
      * right; apply IH; right; exact H.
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


(* Extracted target lemma. *)
Lemma labels_branched_to_app :
  forall c1 c2 lbl,
    Labelset.In lbl (labels_branched_to (c1 ++ c2)) <->
    Labelset.In lbl (labels_branched_to c1) \/ Labelset.In lbl (labels_branched_to c2).
Proof.
  intros c1 c2 lbl.
  rewrite !labels_branched_to_spec.
  split.
  - intros [i [Hin Hb]].
    apply in_app_iff_local in Hin.
    destruct Hin as [Hin | Hin].
    + left. exists i. split; assumption.
    + right. exists i. split; assumption.
  - intros [[i [Hin Hb]] | [i [Hin Hb]]].
    + exists i. split.
      * apply in_app_iff_local. left. exact Hin.
      * exact Hb.
    + exists i. split.
      * apply in_app_iff_local. right. exact Hin.
      * exact Hb.
Qed.

End CoqLoad_2d94969788d5.
