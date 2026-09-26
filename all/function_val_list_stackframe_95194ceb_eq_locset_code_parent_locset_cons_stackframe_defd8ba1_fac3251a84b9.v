(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_parent_locset_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fac3251a84b9.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_parent_locset_cons :
  forall f sp ls c s,
    Linear.parent_locset (Linear.Stackframe f sp ls c :: s) = ls.
Proof.
  intros. reflexivity.
Qed.

End CoqLoad_fac3251a84b9.
