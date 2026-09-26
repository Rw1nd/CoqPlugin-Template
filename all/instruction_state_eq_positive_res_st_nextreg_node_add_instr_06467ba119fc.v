(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_instr_nextreg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06467ba119fc.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_instr_nextreg:
  forall i s,
    st_nextreg
      (match add_instr i s with
       | R _ s' _ => s'
       end) = st_nextreg s.
Proof.
  reflexivity.
Qed.

End CoqLoad_06467ba119fc.
