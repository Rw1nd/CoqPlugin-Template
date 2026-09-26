(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: set_instr_nextreg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_861cd2ce8bfa.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma set_instr_nextreg:
  forall pc i s,
    st_nextreg
      (match set_instr pc i s with
       | R _ s' _ => s'
       end) = st_nextreg s.
Proof.
  reflexivity.
Qed.

End CoqLoad_861cd2ce8bfa.
