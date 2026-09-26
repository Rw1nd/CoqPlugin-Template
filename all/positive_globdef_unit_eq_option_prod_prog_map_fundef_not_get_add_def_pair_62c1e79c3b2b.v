(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_add_def_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_62c1e79c3b2b.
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
Lemma ug_add_def_other:
  forall (m: prog_map) id id' gd,
    id' <> id ->
    (add_def m (id, gd)) ! id' = m ! id'.
Proof.
  intros.
  unfold add_def.
  rewrite PTree.gso; auto.
Qed.

End CoqLoad_62c1e79c3b2b.
