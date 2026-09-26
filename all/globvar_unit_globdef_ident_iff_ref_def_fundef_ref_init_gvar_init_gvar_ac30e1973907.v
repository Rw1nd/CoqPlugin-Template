(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_ref_def_var
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac30e1973907.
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
Lemma ug_ref_def_var:
  forall gv id,
    ref_def (Gvar gv) id <-> ref_init (gvar_init gv) id.
Proof.
  intros.
  split; intro H; simpl in *; assumption.
Qed.

End REFS.
End CoqLoad_ac30e1973907.
