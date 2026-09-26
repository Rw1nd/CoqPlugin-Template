(* Source: extracted_lemmas-gpt/compcert/compcert_16_backend_CleanupLabels.v
   Target lemma: remove_unused_labels_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_326d7274a306.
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

Lemma length_filter_le :
  forall (A : Type) (f : A -> bool) l,
    Nat.le (Datatypes.length (List.filter f l)) (Datatypes.length l).
Proof.
  intros A f l.
  induction l as [|a l IH]; simpl.
  - apply le_n.
  - destruct (f a); simpl.
    + apply le_n_S. exact IH.
    + apply le_S. exact IH.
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


(* Extracted target lemma. *)
Lemma remove_unused_labels_length :
  forall bto c,
    Nat.le (Datatypes.length (remove_unused_labels bto c)) (Datatypes.length c).
Proof.
  intros bto c.
  rewrite remove_unused_labels_filter.
  apply length_filter_le.
Qed.

End CoqLoad_326d7274a306.
