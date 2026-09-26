(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: save_callee_save_prefix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_12f77a6d9918.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.

Lemma save_callee_save_rec_app :
  forall rl ofs k1 k2,
    save_callee_save_rec rl ofs (k1 ++ k2) =
    save_callee_save_rec rl ofs k1 ++ k2.
Proof.
  induction rl as [|r rl IH]; intros ofs k1 k2; simpl.
  - reflexivity.
  - try rewrite IH. reflexivity.
Qed.

Lemma save_callee_save_app :
  forall fe k1 k2,
    save_callee_save fe (k1 ++ k2) =
    save_callee_save fe k1 ++ k2.
Proof.
  intros.
  unfold save_callee_save.
  apply save_callee_save_rec_app.
Qed.


(* Extracted target lemma. *)
Lemma save_callee_save_prefix :
  forall fe k,
    exists prefix, save_callee_save fe k = prefix ++ k.
Proof.
  intros.
  exists (save_callee_save fe []).
  change (save_callee_save fe ([] ++ k) = save_callee_save fe [] ++ k).
  apply save_callee_save_app.
Qed.

End CoqLoad_12f77a6d9918.
