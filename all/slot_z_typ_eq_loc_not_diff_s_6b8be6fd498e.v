(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_stack_different_slot
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6b8be6fd498e.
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
Lemma loc_diff_stack_different_slot :
  forall sl1 sl2 d1 t1 d2 t2,
    sl1 <> sl2 ->
    Loc.diff (S sl1 d1 t1) (S sl2 d2 t2).
Proof.
  intros; simpl; left; exact H.
Qed.

End CoqLoad_6b8be6fd498e.
