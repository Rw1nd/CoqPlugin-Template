(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_undef_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_544cc6f838b6.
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
Lemma locmap_undef_app :
  forall ll1 ll2 m l,
    Locmap.get l (Locmap.undef (ll1 ++ ll2) m) =
    Locmap.get l (Locmap.undef ll2 (Locmap.undef ll1 m)).
Proof.
  intros ll1; induction ll1 as [|a ll1 IH]; intros ll2 m l; simpl.
  - reflexivity.
  - apply IH.
Qed.

End CoqLoad_544cc6f838b6.
