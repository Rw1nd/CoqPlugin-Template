(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_get_set_overlap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9c33ac8fd42c.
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
Lemma locmap_get_set_overlap :
  forall l1 l2 v m,
    l1 <> l2 ->
    ~ Loc.diff l1 l2 ->
    Locmap.get l2 (Locmap.set l1 v m) = Vundef.
Proof.
  intros l1 l2 v m Hneq Hndiff.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l1 l2) as [E | NE].
  - contradiction.
  - destruct (Loc.diff_dec l1 l2) as [D | ND].
    + contradiction.
    + reflexivity.
Qed.

End CoqLoad_9c33ac8fd42c.
