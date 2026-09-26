(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Lgetstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_edcab61fbc2a.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Lgetstack:
  forall sl ofs ty dst bb,
    successors_block (Lgetstack sl ofs ty dst :: bb) = successors_block bb.
Proof.
  reflexivity.
Qed.

End CoqLoad_edcab61fbc2a.
