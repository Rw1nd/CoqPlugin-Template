(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_eq_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_73b2e436d0ce.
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

Lemma slot_eq_decidable :
  forall s1 s2 : slot, {s1 = s2} + {s1 <> s2}.
Proof.
  decide equality.
Qed.

Lemma typ_eq_decidable :
  forall t1 t2 : typ, {t1 = t2} + {t1 <> t2}.
Proof.
  decide equality.
Qed.


(* Extracted target lemma. *)
Lemma loc_eq_decidable :
  forall l1 l2 : loc, {l1 = l2} + {l1 <> l2}.
Proof.
  decide equality; try apply Z.eq_dec; try apply mreg_eq;
    try apply slot_eq_decidable; try apply typ_eq_decidable.
Qed.

End CoqLoad_73b2e436d0ce.
