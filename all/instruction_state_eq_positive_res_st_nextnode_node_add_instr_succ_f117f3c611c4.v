(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_instr_nextnode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f117f3c611c4.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_instr_nextnode:
  forall i s,
    st_nextnode
      (match add_instr i s with
       | R _ s' _ => s'
       end) = Pos.succ (st_nextnode s).
Proof.
  reflexivity.
Qed.

End CoqLoad_f117f3c611c4.
