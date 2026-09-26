(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_moves_cons_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b9102cc505c.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_moves_cons_cons:
  forall s1 sl d1 dl succ,
    add_moves (s1 :: sl) (d1 :: dl) succ =
    bind (add_instr (Iop Omove (s1 :: nil) d1 succ))
         (fun n => add_moves sl dl n).
Proof.
  reflexivity.
Qed.

End CoqLoad_4b9102cc505c.
