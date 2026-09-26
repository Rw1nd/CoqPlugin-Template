(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_norepet_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8c6913995306.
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
Lemma loc_norepet_inv :
  forall x ll,
    Loc.norepet (x :: ll) ->
    Loc.notin x ll /\ Loc.norepet ll.
Proof.
  intros x ll H.
  inversion H; subst; auto.
Qed.

End CoqLoad_8c6913995306.
