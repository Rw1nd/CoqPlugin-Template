(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_regset_inject_get
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5aaa7375fb35.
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


(* Extracted target lemma. *)
Lemma ug_regset_inject_get:
  forall f rs rs' r,
    regset_inject f rs rs' ->
    Val.inject f (rs # r) (rs' # r).
Proof.
  intros f rs rs' r H.
  unfold regset_inject in H.
  auto.
Qed.

End CoqLoad_5aaa7375fb35.
