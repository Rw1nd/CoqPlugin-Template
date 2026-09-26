(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: setpair_twolong_hi
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a5945edbdb45.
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

Lemma loc_diff_regs :
  forall r1 r2, r1 <> r2 -> Loc.diff (R r1) (R r2).
Proof.
  intros; simpl; exact H.
Qed.


(* Extracted target lemma. *)
Lemma setpair_twolong_hi :
  forall hi lo v m,
    hi <> lo ->
    Locmap.get (R hi) (setpair (Twolong hi lo) v m) = Val.hiword v.
Proof.
  intros hi lo v m Hneq.
  unfold Locmap.get.
  unfold setpair.
  unfold Locmap.setpair.
  unfold Locmap.set.
  destruct (Loc.eq (R lo) (R hi)) as [Heq | Hneq' ].
  - exfalso.
    inversion Heq; subst; contradiction.
  - destruct (Loc.diff_dec (R lo) (R hi)) as [Hd | Hndiff].
    + destruct (Loc.eq (R hi) (R hi)) as [ _ | Hneq'2 ].
      * reflexivity.
      * exfalso. apply Hneq'2; reflexivity.
    + exfalso.
      destruct (mreg_eq lo hi) as [Heqreg | Hne_reg].
      * subst hi. contradiction.
      * apply Hndiff. apply loc_diff_regs. exact Hne_reg.
Qed.

End CoqLoad_a5945edbdb45.
