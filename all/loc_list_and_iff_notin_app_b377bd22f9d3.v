(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_notin_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b377bd22f9d3.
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
Lemma loc_notin_app :
  forall l ll1 ll2,
    Loc.notin l (ll1 ++ ll2) <-> Loc.notin l ll1 /\ Loc.notin l ll2.
Proof.
  intros l ll1; induction ll1 as [|a ll1 IH]; intros ll2; simpl.
  - tauto.
  - rewrite IH. tauto.
Qed.

End CoqLoad_b377bd22f9d3.
