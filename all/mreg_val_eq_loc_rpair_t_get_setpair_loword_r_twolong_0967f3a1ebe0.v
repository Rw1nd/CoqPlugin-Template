(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: setpair_twolong_lo
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0967f3a1ebe0.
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
Lemma setpair_twolong_lo :
  forall hi lo v m,
    Locmap.get (R lo) (setpair (Twolong hi lo) v m) = Val.loword v.
Proof.
  intros hi lo v m.
  unfold Locmap.get.
  unfold setpair.
  unfold Locmap.setpair.
  unfold Locmap.set.
  destruct (Loc.eq (R lo) (R lo)) as [Heq | Hneq].
  - simpl. reflexivity.
  - exfalso. apply Hneq. reflexivity.
Qed.

End CoqLoad_0967f3a1ebe0.
