(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: getpair_after_setpair
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3fe78c191571.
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


(* Extracted target lemma. *)
Lemma getpair_after_setpair :
  forall hi lo v m,
    hi <> lo ->
    getpair (Twolong (R hi) (R lo)) (setpair (Twolong hi lo) v m) =
    Val.longofwords (Val.hiword v) (Val.loword v).
Proof.
  intros hi lo v m Hneq.
  unfold getpair.
  change
    (Val.longofwords
       (Locmap.get (R hi) (setpair (Twolong hi lo) v m))
       (Locmap.get (R lo) (setpair (Twolong hi lo) v m)) =
     Val.longofwords (Val.hiword v) (Val.loword v)).
  rewrite setpair_twolong_hi by exact Hneq.
  rewrite setpair_twolong_lo.
  reflexivity.
Qed.

End CoqLoad_3fe78c191571.
