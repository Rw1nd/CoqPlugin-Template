(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_load_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f83e8a39ee3d.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_load_cases :
  forall chunk,
    simplify_load chunk =
    match chunk with
    | Mbool => Mint8unsigned
    | _ => chunk
    end.
Proof.
  destruct chunk; reflexivity.
Qed.

End CoqLoad_f83e8a39ee3d.
