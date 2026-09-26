(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_body_prefix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_97985faac096.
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

Lemma save_callee_save_prefix :
  forall fe k,
    exists prefix, save_callee_save fe k = prefix ++ k.
Proof.
  intros.
  exists (save_callee_save fe []).
  change (save_callee_save fe ([] ++ k) = save_callee_save fe [] ++ k).
  apply save_callee_save_app.
Qed.


(* Extracted target lemma. *)
Lemma transl_body_prefix :
  forall f fe,
    exists prefix,
      transl_body f fe = prefix ++ transl_code fe (Linear.fn_code f).
Proof.
  intros.
  unfold transl_body.
  destruct (save_callee_save_prefix fe (transl_code fe (Linear.fn_code f)))
    as [prefix Hprefix].
  exists prefix.
  exact Hprefix.
Qed.

End CoqLoad_97985faac096.
