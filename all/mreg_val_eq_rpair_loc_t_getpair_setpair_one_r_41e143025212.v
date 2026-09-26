(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: getpair_after_setpair_one
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_41e143025212.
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

Lemma locmap_get_set_same_reg :
  forall r v m,
    Locmap.get (R r) (Locmap.set (R r) v m) = v.
Proof.
  intros.
  rewrite locmap_get_set_same.
  reflexivity.
Qed.

Lemma setpair_one_same :
  forall r v m,
    Locmap.get (R r) (setpair (One r) v m) = v.
Proof.
  intros.
  unfold setpair.
  apply locmap_get_set_same_reg.
Qed.


(* Extracted target lemma. *)
Lemma getpair_after_setpair_one :
  forall r v m,
    getpair (One (R r)) (setpair (One r) v m) = v.
Proof.
  intros.
  unfold getpair.
  apply setpair_one_same.
Qed.

End CoqLoad_41e143025212.
