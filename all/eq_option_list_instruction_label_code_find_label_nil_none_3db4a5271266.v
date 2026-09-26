(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_label_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3db4a5271266.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_label_nil :
  forall lbl,
    Linear.find_label lbl nil = None.
Proof.
  intros. reflexivity.
Qed.

End CoqLoad_3db4a5271266.
