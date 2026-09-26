(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_91fa46044b1e.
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
Lemma loc_diff_decidable :
  forall l1 l2, {Loc.diff l1 l2} + {~ Loc.diff l1 l2}.
Proof.
  intros l1 l2; apply Loc.diff_dec.
Qed.

End CoqLoad_91fa46044b1e.
