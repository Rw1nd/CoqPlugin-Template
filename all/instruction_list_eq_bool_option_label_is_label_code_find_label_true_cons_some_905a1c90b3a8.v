(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_label_cons_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_905a1c90b3a8.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_label_cons_true :
  forall lbl i c,
    Linear.is_label lbl i = true ->
    Linear.find_label lbl (i :: c) = Some c.
Proof.
  intros. simpl. now rewrite H.
Qed.

End CoqLoad_905a1c90b3a8.
