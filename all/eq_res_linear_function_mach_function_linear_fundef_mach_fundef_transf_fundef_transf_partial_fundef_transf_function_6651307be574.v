(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transf_fundef_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6651307be574.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transf_fundef_eq :
  forall f,
    transf_fundef f = AST.transf_partial_fundef transf_function f.
Proof.
  reflexivity.
Qed.

End CoqLoad_6651307be574.
