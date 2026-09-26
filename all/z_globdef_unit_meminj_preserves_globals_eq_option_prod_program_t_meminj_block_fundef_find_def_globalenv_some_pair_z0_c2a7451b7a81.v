(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_meminj_preserves_globals_defs_rev_inject_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c2a7451b7a81.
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
Lemma ug_meminj_preserves_globals_defs_rev_inject_zero:
  forall f b b' delta gd,
    meminj_preserves_globals p tp used f ->
    f b = Some (b', delta) ->
    Genv.find_def (Genv.globalenv tp) b' = Some gd ->
    delta = 0.
Proof.
  intros f b b' delta gd Hpg Hf Hdef.
  destruct Hpg as [H1 H2 H3 H4 H5].
  destruct (H5 _ _ _ _ Hf Hdef) as [Hsrc Hzero].
  exact Hzero.
Qed.

End PROGRAM_PAIR.
End CoqLoad_c2a7451b7a81.
