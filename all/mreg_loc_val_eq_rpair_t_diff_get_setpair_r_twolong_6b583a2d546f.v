(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: setpair_twolong_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6b583a2d546f.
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

Lemma loc_diff_irrefl :
  forall l, ~ Loc.diff l l.
Proof.
  intros l.
  apply Loc.same_not_diff.
Qed.


(* Extracted target lemma. *)
Lemma setpair_twolong_other :
  forall hi lo l v m,
    Loc.diff (R hi) l ->
    Loc.diff (R lo) l ->
    Locmap.get l (setpair (Twolong hi lo) v m) = Locmap.get l m.
Proof.
  intros hi lo l v m Hhi Hlo.
  unfold Locmap.get.
  unfold setpair.
  unfold Locmap.setpair.
  unfold Locmap.set.
  (* Outer set at R lo does not affect l since Loc.diff (R lo) l holds. *)
  destruct (Loc.eq (R lo) l) as [Heq | Hneq].
  - subst l.
    exfalso.
    apply (loc_diff_irrefl (R lo)); exact Hlo.
  - destruct (Loc.diff_dec (R lo) l) as [Hd | Hnd].
    + (* Reduce to the inner set at R hi. *)
      destruct (Loc.eq (R hi) l) as [Heq2 | _].
      * subst l.
        exfalso.
        apply (loc_diff_irrefl (R hi)); exact Hhi.
      * destruct (Loc.diff_dec (R hi) l) as [Hd2 | Hnd2].
        -- reflexivity.
        -- exfalso; apply Hnd2; exact Hhi.
    + exfalso; apply Hnd; exact Hlo.
Qed.

End CoqLoad_6b583a2d546f.
