(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: save_callee_save_rec_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8dff64434fa4.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma save_callee_save_rec_cons :
  forall r rl ofs k,
    save_callee_save_rec (r :: rl) ofs k =
      let ty := mreg_type r in
      let sz := AST.typesize ty in
      let ofs1 := align ofs sz in
      Msetstack r (Ptrofs.repr ofs1) ty
      :: save_callee_save_rec rl (ofs1 + sz) k.
Proof.
  reflexivity.
Qed.

End CoqLoad_8dff64434fa4.
