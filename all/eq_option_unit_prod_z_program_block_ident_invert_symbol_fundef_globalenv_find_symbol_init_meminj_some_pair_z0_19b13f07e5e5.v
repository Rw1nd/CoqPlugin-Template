(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_init_meminj_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_19b13f07e5e5.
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

End REFS.

Section WORKSET.

Variable p: program.

End WORKSET.

Section MATCH_PROG.

End MATCH_PROG.

Section PROGRAM_PAIR.

Variables p tp: program.

Variable used: IS.t.


(* Extracted target lemma. *)
Lemma ug_init_meminj_some:
  forall b id b',
    Genv.invert_symbol (Genv.globalenv p) b = Some id ->
    Genv.find_symbol (Genv.globalenv tp) id = Some b' ->
    init_meminj p tp b = Some (b', 0).
Proof.
  intros b id b' Hinv Hsym.
  unfold init_meminj.
  rewrite Hinv.
  rewrite Hsym.
  reflexivity.
Qed.

End PROGRAM_PAIR.
End CoqLoad_19b13f07e5e5.
