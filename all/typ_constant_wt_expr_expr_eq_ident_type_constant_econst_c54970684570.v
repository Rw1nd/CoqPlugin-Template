(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_expr_Econst_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c54970684570.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_expr_Econst_inv:
  forall env c t,
    wt_expr env (Econst c) t ->
    t = type_constant c.
Proof.
  intros env c t H.
  inversion H; subst; auto.
Qed.

End CoqLoad_c54970684570.
