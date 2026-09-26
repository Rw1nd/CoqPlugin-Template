(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: restore_callee_save_rec_prefix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_adddd34141fb.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.

Lemma restore_callee_save_rec_app :
  forall rl ofs k1 k2,
    restore_callee_save_rec rl ofs (k1 ++ k2) =
    restore_callee_save_rec rl ofs k1 ++ k2.
Proof.
  induction rl as [|r rl IH]; intros ofs k1 k2; simpl.
  - reflexivity.
  - try rewrite IH. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma restore_callee_save_rec_prefix :
  forall rl ofs k,
    exists prefix, restore_callee_save_rec rl ofs k = prefix ++ k.
Proof.
  intros.
  exists (restore_callee_save_rec rl ofs []).
  change (restore_callee_save_rec rl ofs ([] ++ k) =
          restore_callee_save_rec rl ofs [] ++ k).
  apply restore_callee_save_rec_app.
Qed.

End CoqLoad_adddd34141fb.
