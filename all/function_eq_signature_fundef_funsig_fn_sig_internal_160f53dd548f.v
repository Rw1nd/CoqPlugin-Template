(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_funsig_internal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_160f53dd548f.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_funsig_internal :
  forall f,
    Linear.funsig (Internal f) = Linear.fn_sig f.
Proof.
  intros. reflexivity.
Qed.

End CoqLoad_160f53dd548f.
