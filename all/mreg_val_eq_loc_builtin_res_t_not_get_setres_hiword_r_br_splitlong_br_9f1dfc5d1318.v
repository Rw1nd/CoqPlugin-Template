(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: setres_splitlong_hi
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9f1dfc5d1318.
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

Lemma loc_diff_regs :
  forall r1 r2, r1 <> r2 -> Loc.diff (R r1) (R r2).
Proof.
  intros; simpl; exact H.
Qed.

Lemma locmap_get_set_same :
  forall l v m,
    Locmap.get l (Locmap.set l v m) =
    match l with
    | R _ => v
    | S _ _ ty => Val.load_result (chunk_of_type ty) v
    end.
Proof.
  intros l v m.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l l) as [E | NE].
  - destruct l; reflexivity.
  - exfalso; apply NE; reflexivity.
Qed.

Lemma locmap_get_set_diff :
  forall l1 l2 v m,
    Loc.diff l1 l2 ->
    Locmap.get l2 (Locmap.set l1 v m) = Locmap.get l2 m.
Proof.
  intros l1 l2 v m Hdiff.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l1 l2) as [E | NE].
  - subst l2. exfalso. apply (loc_diff_irrefl l1). exact Hdiff.
  - destruct (Loc.diff_dec l1 l2) as [D | ND].
    + reflexivity.
    + contradiction.
Qed.


(* Extracted target lemma. *)
Lemma setres_splitlong_hi :
  forall hi lo v m,
    hi <> lo ->
    Locmap.get (R hi) (setres (BR_splitlong (BR hi) (BR lo)) v m) =
    Val.hiword v.
Proof.
  intros hi lo v m Hneq.
  simpl.
  rewrite locmap_get_set_diff.
  - rewrite locmap_get_set_same.
    reflexivity.
  - apply loc_diff_regs. congruence.
Qed.

End CoqLoad_9f1dfc5d1318.
