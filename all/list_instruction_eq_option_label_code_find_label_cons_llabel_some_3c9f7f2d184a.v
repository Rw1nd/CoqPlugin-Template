(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_label_head
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c9f7f2d184a.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_label_head :
  forall lbl c,
    Linear.find_label lbl (Linear.Llabel lbl :: c) = Some c.
Proof.
  intros. simpl. destruct (peq lbl lbl); congruence.
Qed.

End CoqLoad_3c9f7f2d184a.
