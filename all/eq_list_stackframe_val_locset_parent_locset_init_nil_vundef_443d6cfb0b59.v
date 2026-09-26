(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_parent_locset_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_443d6cfb0b59.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_parent_locset_nil :
  Linear.parent_locset nil = Locmap.init Vundef.
Proof.
  reflexivity.
Qed.

End CoqLoad_443d6cfb0b59.
