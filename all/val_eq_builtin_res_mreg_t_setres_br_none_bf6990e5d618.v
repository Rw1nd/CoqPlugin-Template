(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: setres_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf6990e5d618.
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
Lemma setres_none :
  forall v m, setres BR_none v m = m.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_bf6990e5d618.
