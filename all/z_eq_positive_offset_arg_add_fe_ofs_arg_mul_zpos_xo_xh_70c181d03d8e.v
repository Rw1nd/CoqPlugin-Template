(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: offset_arg_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_70c181d03d8e.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma offset_arg_eq :
  forall x,
    offset_arg x = fe_ofs_arg + 4 * x.
Proof.
  reflexivity.
Qed.

End CoqLoad_70c181d03d8e.
