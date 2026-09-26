(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: slot_eq_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6688a089e87.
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
Lemma slot_eq_decidable :
  forall s1 s2 : slot, {s1 = s2} + {s1 <> s2}.
Proof.
  decide equality.
Qed.

End CoqLoad_b6688a089e87.
