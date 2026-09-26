(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_add_def_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28f9acab8782.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Integers Values Memory Globalenvs Events Smallstep.

From compcert Require Import Op Registers RTL.

From compcert Require Import Unusedglob.

From compcert Require Import Unusedglobproof.

Definition add_def (m: prog_map) (idg: ident * globdef fundef unit) : prog_map :=
  PTree.set (fst idg) (snd idg) m.


(* Extracted target lemma. *)
Lemma ug_add_def_same:
  forall (m: prog_map) id gd,
    (add_def m (id, gd)) ! id = Some gd.
Proof.
  intros.
  unfold add_def.
  rewrite PTree.gss.
  reflexivity.
Qed.

End CoqLoad_28f9acab8782.
