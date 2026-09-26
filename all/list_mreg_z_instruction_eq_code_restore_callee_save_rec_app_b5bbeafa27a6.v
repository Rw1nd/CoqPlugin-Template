(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: restore_callee_save_rec_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b5bbeafa27a6.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma restore_callee_save_rec_app :
  forall rl ofs k1 k2,
    restore_callee_save_rec rl ofs (k1 ++ k2) =
    restore_callee_save_rec rl ofs k1 ++ k2.
Proof.
  induction rl as [|r rl IH]; intros ofs k1 k2; simpl.
  - reflexivity.
  - try rewrite IH. reflexivity.
Qed.

End CoqLoad_b5bbeafa27a6.
