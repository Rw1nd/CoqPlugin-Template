(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: getpair_twolong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06793770884c.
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
Lemma getpair_twolong :
  forall l1 l2 m,
    getpair (Twolong l1 l2) m =
    Val.longofwords (Locmap.get l1 m) (Locmap.get l2 m).
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_06793770884c.
