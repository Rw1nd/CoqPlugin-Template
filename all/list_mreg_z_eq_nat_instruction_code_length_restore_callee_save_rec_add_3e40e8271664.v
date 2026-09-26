(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: restore_callee_save_rec_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3e40e8271664.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma restore_callee_save_rec_length :
  forall rl ofs k,
    List.length (restore_callee_save_rec rl ofs k) =
    Nat.add (List.length rl) (List.length k).
Proof.
  induction rl as [|r rl IH]; intros ofs k; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

End CoqLoad_3e40e8271664.
