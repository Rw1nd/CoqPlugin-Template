(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_low_bound_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_efc732c54425.
From Coq Require Import OrderedType.

From compcert Require Import Coqlib Maps Ordered AST Values.

From compcert Require Export Machregs.

From compcert Require Import Locations.

Require Import List ZArith Lia.

Definition getpair := Locmap.getpair.

Definition setpair := Locmap.setpair.

Definition setres := Locmap.setres.

Import ListNotations.

Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma loc_diff_low_bound_reg :
  forall r, OrderedLoc.diff_low_bound (R r) = R r.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_efc732c54425.
