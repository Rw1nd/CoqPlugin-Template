(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_is_label_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_246760ddf7f6.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_is_label_false :
  forall lbl i,
    i <> Linear.Llabel lbl ->
    Linear.is_label lbl i = false.
Proof.
  intros lbl i Hneq.
  destruct i; simpl; auto.
  destruct (peq lbl l); subst; [contradiction|reflexivity].
Qed.

End CoqLoad_246760ddf7f6.
