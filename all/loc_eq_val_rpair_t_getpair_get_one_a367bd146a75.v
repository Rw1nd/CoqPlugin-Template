(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: getpair_one
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a367bd146a75.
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
Lemma getpair_one :
  forall l m,
    getpair (One l) m = Locmap.get l m.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_a367bd146a75.
