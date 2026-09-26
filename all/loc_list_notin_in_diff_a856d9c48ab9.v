(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_notin_In
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a856d9c48ab9.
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
Lemma loc_notin_In :
  forall l ll x,
    Loc.notin l ll ->
    In x ll ->
    Loc.diff l x.
Proof.
  intros l ll; induction ll as [|a ll IH]; intros x Hnotin Hin.
  - contradiction.
  - simpl in Hnotin. destruct Hnotin as [Hd Hnotin].
    simpl in Hin. destruct Hin as [Hin | Hin].
    + subst x; exact Hd.
    + apply IH with (x := x); assumption.
Qed.

End CoqLoad_a856d9c48ab9.
