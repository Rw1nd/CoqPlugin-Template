(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: restore_callee_save_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_119d8e28af84.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.

Lemma restore_callee_save_rec_length :
  forall rl ofs k,
    List.length (restore_callee_save_rec rl ofs k) =
    Nat.add (List.length rl) (List.length k).
Proof.
  induction rl as [|r rl IH]; intros ofs k; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.


(* Extracted target lemma. *)
Lemma restore_callee_save_length :
  forall fe k,
    List.length (restore_callee_save fe k) =
    Nat.add (List.length (fe_used_callee_save fe)) (List.length k).
Proof.
  intros.
  unfold restore_callee_save.
  apply restore_callee_save_rec_length.
Qed.

End CoqLoad_119d8e28af84.
