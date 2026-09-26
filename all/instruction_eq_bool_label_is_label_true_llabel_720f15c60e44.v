(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_is_label_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_720f15c60e44.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_is_label_true :
  forall lbl i,
    Linear.is_label lbl i = true ->
    i = Linear.Llabel lbl.
Proof.
  intros lbl i H.
  destruct i; simpl in H; try discriminate.
  destruct (peq lbl l); congruence.
Qed.

End CoqLoad_720f15c60e44.
