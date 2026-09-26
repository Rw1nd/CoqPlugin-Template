(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_store_Mbool
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4636b638b939.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_store_Mbool :
  simplify_store Mbool = Mint8unsigned.
Proof.
  reflexivity.
Qed.

End CoqLoad_4636b638b939.
