(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: save_callee_save_rec_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cb1e2bc34d6e.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma save_callee_save_rec_app :
  forall rl ofs k1 k2,
    save_callee_save_rec rl ofs (k1 ++ k2) =
    save_callee_save_rec rl ofs k1 ++ k2.
Proof.
  induction rl as [|r rl IH]; intros ofs k1 k2; simpl.
  - reflexivity.
  - try rewrite IH. reflexivity.
Qed.

End CoqLoad_cb1e2bc34d6e.
