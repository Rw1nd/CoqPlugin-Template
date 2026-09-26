(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Ltailcall_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28219f9bd3d8.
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

Lemma restore_callee_save_length :
  forall fe k,
    List.length (restore_callee_save fe k) =
    Nat.add (List.length (fe_used_callee_save fe)) (List.length k).
Proof.
  intros.
  unfold restore_callee_save.
  apply restore_callee_save_rec_length.
Qed.


(* Extracted target lemma. *)
Lemma transl_instr_Ltailcall_length :
  forall fe sg ros k,
    List.length (transl_instr fe (Ltailcall sg ros) k) =
    Nat.add (List.length (fe_used_callee_save fe)) (Nat.succ (List.length k)).
Proof.
  intros.
  unfold transl_instr.
  rewrite restore_callee_save_length.
  simpl.
  reflexivity.
Qed.

End CoqLoad_28219f9bd3d8.
