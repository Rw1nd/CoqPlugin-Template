(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_load_Mbool
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1d62e5e47fa1.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_load_Mbool :
  simplify_load Mbool = Mint8unsigned.
Proof.
  reflexivity.
Qed.

End CoqLoad_1d62e5e47fa1.
