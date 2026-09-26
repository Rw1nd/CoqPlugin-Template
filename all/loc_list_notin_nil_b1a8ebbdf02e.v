(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_notin_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b1a8ebbdf02e.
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
Lemma loc_notin_nil :
  forall l, Loc.notin l nil.
Proof.
  intros; simpl; exact I.
Qed.

End CoqLoad_b1a8ebbdf02e.
