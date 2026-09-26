(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_meminj_preserves_globals_symbols_inject_3
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1303410f1954.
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
Lemma ug_meminj_preserves_globals_symbols_inject_3:
  forall f id b',
    meminj_preserves_globals p tp used f ->
    Genv.find_symbol (Genv.globalenv tp) id = Some b' ->
    exists b, Genv.find_symbol (Genv.globalenv p) id = Some b /\ f b = Some (b', 0).
Proof.
  intros f id b' Hpg Hsym.
  destruct Hpg as [H1 H2 H3 H4 H5].
  eauto.
Qed.

End PROGRAM_PAIR.
End CoqLoad_1303410f1954.
