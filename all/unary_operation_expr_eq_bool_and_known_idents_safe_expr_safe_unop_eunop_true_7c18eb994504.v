(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_safe_expr_unop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c18eb994504.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_safe_expr_unop_inv:
  forall ki op a,
    safe_expr ki (Eunop op a) = true ->
    safe_unop op = true /\ safe_expr ki a = true.
Proof.
  intros ki op a H.
  simpl in H.
  apply andb_true_iff in H.
  exact H.
Qed.

End CoqLoad_7c18eb994504.
