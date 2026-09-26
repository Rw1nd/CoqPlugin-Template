(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_is_label_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6fa526b9eb29.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_is_label_intro :
  forall lbl,
    Linear.is_label lbl (Linear.Llabel lbl) = true.
Proof.
  intros. simpl. destruct (peq lbl lbl); congruence.
Qed.

End CoqLoad_6fa526b9eb29.
