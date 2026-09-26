(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_notin_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_429a840be7a2.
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
Lemma loc_notin_cons_inv :
  forall l x ll,
    Loc.notin l (x :: ll) ->
    Loc.diff l x /\ Loc.notin l ll.
Proof.
  intros; simpl in H; exact H.
Qed.

End CoqLoad_429a840be7a2.
