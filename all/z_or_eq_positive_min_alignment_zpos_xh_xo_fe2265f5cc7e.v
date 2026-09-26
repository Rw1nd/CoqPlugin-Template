(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: min_alignment_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fe2265f5cc7e.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma min_alignment_cases:
  forall sz,
    min_alignment sz = 1 \/ min_alignment sz = 2 \/
    min_alignment sz = 4 \/ min_alignment sz = 8.
Proof.
  intros sz.
  unfold min_alignment.
  destruct (zle sz 1).
  - left; reflexivity.
  - destruct (zle sz 2).
    + right; left; reflexivity.
    + destruct (zle sz 4).
      * right; right; left; reflexivity.
      * right; right; right; reflexivity.
Qed.

End CoqLoad_fe2265f5cc7e.
