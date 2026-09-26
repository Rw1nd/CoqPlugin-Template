(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_ref_function_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_749b7e20746b.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Integers Values Memory Globalenvs Events Smallstep.

From compcert Require Import Op Registers RTL.

From compcert Require Import Unusedglob.

From compcert Require Import Unusedglobproof.

Definition add_def (m: prog_map) (idg: ident * globdef fundef unit) : prog_map :=
  PTree.set (fst idg) (snd idg) m.

Section VALID_USED_SET.

End VALID_USED_SET.

Section USED_SET_CLOSED.

Variable p: program.

End USED_SET_CLOSED.

Section REFS.


(* Extracted target lemma. *)
Lemma ug_ref_function_intro:
  forall f id pc i,
    (fn_code f) ! pc = Some i ->
    List.In id (ref_instruction i) ->
    ref_function f id.
Proof.
  intros.
  exists pc, i.
  auto.
Qed.

End REFS.
End CoqLoad_749b7e20746b.
