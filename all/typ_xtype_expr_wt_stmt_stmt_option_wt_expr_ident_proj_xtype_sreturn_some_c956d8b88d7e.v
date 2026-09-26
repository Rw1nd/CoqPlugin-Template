(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_Sreturn_some_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c956d8b88d7e.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_stmt_Sreturn_some_inv:
  forall env tret a,
    wt_stmt env tret (Sreturn (Some a)) ->
    wt_expr env a (proj_xtype tret).
Proof.
  intros env tret a H.
  inversion H; subst; auto.
Qed.

End CoqLoad_c956d8b88d7e.
