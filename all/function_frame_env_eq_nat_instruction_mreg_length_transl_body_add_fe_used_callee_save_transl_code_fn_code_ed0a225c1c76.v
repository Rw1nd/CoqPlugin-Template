(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_body_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ed0a225c1c76.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.

Lemma save_callee_save_rec_length :
  forall rl ofs k,
    List.length (save_callee_save_rec rl ofs k) =
    Nat.add (List.length rl) (List.length k).
Proof.
  induction rl as [|r rl IH]; intros ofs k; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.

Lemma save_callee_save_length :
  forall fe k,
    List.length (save_callee_save fe k) =
    Nat.add (List.length (fe_used_callee_save fe)) (List.length k).
Proof.
  intros.
  unfold save_callee_save.
  apply save_callee_save_rec_length.
Qed.


(* Extracted target lemma. *)
Lemma transl_body_length :
  forall f fe,
    List.length (transl_body f fe) =
    Nat.add (List.length (fe_used_callee_save fe))
            (List.length (transl_code fe (Linear.fn_code f))).
Proof.
  intros.
  unfold transl_body.
  apply save_callee_save_length.
Qed.

End CoqLoad_ed0a225c1c76.
