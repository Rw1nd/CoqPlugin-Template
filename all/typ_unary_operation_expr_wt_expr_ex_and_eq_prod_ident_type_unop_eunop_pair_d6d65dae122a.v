(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_expr_Eunop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d6d65dae122a.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_expr_Eunop_inv:
  forall env op a t,
    wt_expr env (Eunop op a) t ->
    exists targ,
      type_unop op = (targ, t) /\ wt_expr env a targ.
Proof.
  intros env op a t H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_d6d65dae122a.
