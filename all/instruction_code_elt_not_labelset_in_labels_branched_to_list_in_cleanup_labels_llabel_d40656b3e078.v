(* Source: extracted_lemmas-gpt/compcert/compcert_16_backend_CleanupLabels.v
   Target lemma: cleanup_labels_label_removed_if_unused
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d40656b3e078.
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

Lemma remove_unused_labels_label_iff :
  forall bto c lbl,
    List.In (Llabel lbl) (remove_unused_labels bto c) <->
    List.In (Llabel lbl) c /\ Labelset.In lbl bto.
Proof.
  intros bto c lbl.
  rewrite in_remove_unused_labels.
  simpl.
  split.
  - intros [Hin Hm].
    split; auto.
    apply Labelset.mem_2.
    exact Hm.
  - intros [Hin HIn].
    split; auto.
    apply Labelset.mem_1.
    exact HIn.
Qed.

Lemma cleanup_labels_label_iff :
  forall c lbl,
    List.In (Llabel lbl) (cleanup_labels c) <->
    List.In (Llabel lbl) c /\ Labelset.In lbl (labels_branched_to c).
Proof.
  intros c lbl.
  unfold cleanup_labels.
  apply remove_unused_labels_label_iff.
Qed.

Lemma cleanup_labels_remaining_label_targeted :
  forall c lbl,
    List.In (Llabel lbl) (cleanup_labels c) ->
    Labelset.In lbl (labels_branched_to c).
Proof.
  intros c lbl H.
  apply (proj1 (cleanup_labels_label_iff c lbl)) in H.
  tauto.
Qed.


(* Extracted target lemma. *)
Lemma cleanup_labels_label_removed_if_unused :
  forall c lbl,
    ~ Labelset.In lbl (labels_branched_to c) ->
    ~ List.In (Llabel lbl) (cleanup_labels c).
Proof.
  intros c lbl Hnot Hin.
  apply Hnot.
  apply cleanup_labels_remaining_label_targeted with (c := c).
  exact Hin.
Qed.

End CoqLoad_d40656b3e078.
