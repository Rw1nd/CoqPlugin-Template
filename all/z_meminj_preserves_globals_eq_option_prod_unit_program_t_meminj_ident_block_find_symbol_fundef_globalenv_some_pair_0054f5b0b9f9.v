(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_meminj_preserves_globals_symbols_inject_1_target
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0054f5b0b9f9.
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

Lemma ug_meminj_preserves_globals_symbols_inject_1:
  forall f id b b' delta,
    meminj_preserves_globals p tp used f ->
    f b = Some (b', delta) ->
    Genv.find_symbol (Genv.globalenv p) id = Some b ->
    delta = 0 /\ Genv.find_symbol (Genv.globalenv tp) id = Some b'.
Proof.
  intros f id b b' delta Hpg Hf Hsym.
  destruct Hpg as [H1 H2 H3 H4 H5].
  eauto.
Qed.


(* Extracted target lemma. *)
Lemma ug_meminj_preserves_globals_symbols_inject_1_target:
  forall f id b b' delta,
    meminj_preserves_globals p tp used f ->
    f b = Some (b', delta) ->
    Genv.find_symbol (Genv.globalenv p) id = Some b ->
    Genv.find_symbol (Genv.globalenv tp) id = Some b'.
Proof.
  intros f id b b' delta Hpg Hf Hsym.
  destruct (ug_meminj_preserves_globals_symbols_inject_1 f id b b' delta Hpg Hf Hsym) as [Hzero Htgt].
  exact Htgt.
Qed.

End PROGRAM_PAIR.
End CoqLoad_0054f5b0b9f9.
