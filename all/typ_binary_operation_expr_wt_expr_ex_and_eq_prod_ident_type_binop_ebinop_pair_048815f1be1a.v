(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_expr_Ebinop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_048815f1be1a.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_expr_Ebinop_inv:
  forall env op a1 a2 t,
    wt_expr env (Ebinop op a1 a2) t ->
    exists targ1 targ2,
      type_binop op = (targ1, targ2, t) /\
      wt_expr env a1 targ1 /\
      wt_expr env a2 targ2.
Proof.
  intros env op a1 a2 t H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_048815f1be1a.
