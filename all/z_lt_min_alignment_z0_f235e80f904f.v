(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: min_alignment_pos
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f235e80f904f.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.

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


(* Extracted target lemma. *)
Lemma min_alignment_pos:
  forall sz,
    (0 < min_alignment sz)%Z.
Proof.
  intros sz.
  destruct (min_alignment_cases sz) as [H | [H | [H | H]]];
    rewrite H; lia.
Qed.

End CoqLoad_f235e80f904f.
