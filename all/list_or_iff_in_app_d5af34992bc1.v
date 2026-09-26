(* Source: extracted_lemmas-gpt/compcert/compcert_16_backend_CleanupLabels.v
   Target lemma: in_app_iff_local
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d5af34992bc1.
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


(* Extracted target lemma. *)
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

End CoqLoad_d5af34992bc1.
