(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_irrefl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_335fb3c0827f.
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
Lemma loc_diff_irrefl :
  forall l, ~ Loc.diff l l.
Proof.
  intros l.
  apply Loc.same_not_diff.
Qed.

End CoqLoad_335fb3c0827f.
