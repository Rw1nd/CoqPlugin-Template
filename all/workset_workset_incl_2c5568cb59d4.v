(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_workset_incl_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c5568cb59d4.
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


(* Extracted target lemma. *)
Lemma ug_workset_incl_trans:
  forall w1 w2 w3,
    workset_incl w1 w2 ->
    workset_incl w2 w3 ->
    workset_incl w1 w3.
Proof.
  intros w1 w2 w3 H12 H23.
  inversion H12 as [SEEN12 TODO12 TRACK12]; subst.
  inversion H23 as [SEEN23 TODO23 TRACK23]; subst.
  constructor.
  - intros id Hin.
    apply SEEN23.
    apply SEEN12.
    exact Hin.
  - intros id Hin.
    apply TODO23.
    apply TODO12.
    exact Hin.
  - intros id Hin.
    destruct (TRACK23 id Hin) as [Hseen2 | Htodo3].
    + destruct (TRACK12 id Hseen2) as [Hseen1 | Htodo2].
      * left. exact Hseen1.
      * right. apply TODO23. exact Htodo2.
    + right. exact Htodo3.
Qed.

End CoqLoad_2c5568cb59d4.
