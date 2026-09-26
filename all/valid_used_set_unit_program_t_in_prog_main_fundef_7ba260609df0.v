(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_valid_used_set_main
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7ba260609df0.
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


(* Extracted target lemma. *)
Lemma ug_valid_used_set_main:
  forall p u,
    valid_used_set p u ->
    IS.In (prog_main p) u.
Proof.
  intros p u Hvalid.
  destruct Hvalid as [Hclosed Hmain Hpublic Hdefined].
  exact Hmain.
Qed.

End VALID_USED_SET.
End CoqLoad_7ba260609df0.
