(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: val_load_result_Vundef
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d38fe6d7fadc.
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
Lemma val_load_result_Vundef :
  forall chunk, Val.load_result chunk Vundef = Vundef.
Proof.
  intros chunk; destruct chunk; reflexivity.
Qed.

End CoqLoad_d38fe6d7fadc.
