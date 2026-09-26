(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_prog_1_source_def_kept
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1d3e0eaa4ae5.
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

Lemma ug_match_prog_1_def_true:
  forall u p tp id,
    match_prog_1 u p tp ->
    IS.mem id u = true ->
    (prog_defmap tp) ! id = (prog_defmap p) ! id.
Proof.
  intros u p tp id Hm Hmem.
  destruct Hm as [Hmain Hpublic Hdef Huniq].
  rewrite Hdef.
  rewrite Hmem.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma ug_match_prog_1_source_def_kept:
  forall u p tp id gd,
    match_prog_1 u p tp ->
    IS.mem id u = true ->
    (prog_defmap p) ! id = Some gd ->
    (prog_defmap tp) ! id = Some gd.
Proof.
  intros u p tp id gd Hm Hmem Hsrc.
  rewrite ug_match_prog_1_def_true with (u := u) (p := p) (tp := tp); auto.
Qed.

End MATCH_PROG.
End CoqLoad_1d3e0eaa4ae5.
