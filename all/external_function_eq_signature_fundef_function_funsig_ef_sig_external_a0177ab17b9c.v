(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_funsig_external
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a0177ab17b9c.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_funsig_external :
  forall ef,
    Linear.funsig (External ef) = ef_sig ef.
Proof.
  intros. reflexivity.
Qed.

End CoqLoad_a0177ab17b9c.
