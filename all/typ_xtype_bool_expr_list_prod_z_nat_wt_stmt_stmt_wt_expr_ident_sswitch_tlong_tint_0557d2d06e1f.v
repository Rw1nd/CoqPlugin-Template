(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_Sswitch_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0557d2d06e1f.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_stmt_Sswitch_inv:
  forall env tret sz a tbl dfl,
    wt_stmt env tret (Sswitch sz a tbl dfl) ->
    wt_expr env a (if sz then Tlong else Tint).
Proof.
  intros env tret sz a tbl dfl H.
  inversion H; subst; auto.
Qed.

End CoqLoad_0557d2d06e1f.
