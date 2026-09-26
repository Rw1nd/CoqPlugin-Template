(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: reserve_regs_nextreg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5b6727b4dc0a.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma reserve_regs_nextreg:
  forall n s,
    st_nextreg
      (match reserve_regs n s with
       | R _ s' _ => s'
       end) = Pos.add (st_nextreg s) n.
Proof.
  reflexivity.
Qed.

End CoqLoad_5b6727b4dc0a.
