(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_mreg_eq_dec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bff191dfa322.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_mreg_eq_dec:
  forall (r1 r2: mreg), {r1 = r2} + {r1 <> r2}.
Proof.
  decide equality.
Qed.

End CoqLoad_bff191dfa322.
