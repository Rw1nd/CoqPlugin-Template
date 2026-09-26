(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_ref_def_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c45a5c651df5.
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
Lemma ug_ref_def_inv:
  forall gd id,
    ref_def gd id ->
    (exists fd, gd = Gfun fd /\ ref_fundef fd id) \/
    (exists gv, gd = Gvar gv /\ ref_init (gvar_init gv) id).
Proof.
  intros gd id H.
  destruct gd as [fd | gv].
  - left.
    exists fd.
    split.
    + reflexivity.
    + simpl in H.
      exact H.
  - right.
    exists gv.
    split.
    + reflexivity.
    + simpl in H.
      exact H.
Qed.

End REFS.
End CoqLoad_c45a5c651df5.
