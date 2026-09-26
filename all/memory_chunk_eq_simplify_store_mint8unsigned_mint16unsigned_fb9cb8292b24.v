(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_store_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fb9cb8292b24.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_store_cases :
  forall chunk,
    simplify_store chunk =
    match chunk with
    | Mbool => Mint8unsigned
    | Mint8signed => Mint8unsigned
    | Mint16signed => Mint16unsigned
    | _ => chunk
    end.
Proof.
  destruct chunk; reflexivity.
Qed.

End CoqLoad_fb9cb8292b24.
