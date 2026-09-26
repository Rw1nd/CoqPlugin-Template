(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_safe_expr_binop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f1c79f4717b5.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_safe_expr_binop_inv:
  forall ki op a1 a2,
    safe_expr ki (Ebinop op a1 a2) = true ->
    safe_binop op = true /\ safe_expr ki a1 = true /\ safe_expr ki a2 = true.
Proof.
  intros ki op a1 a2 H.
  simpl in H.
  apply andb_true_iff in H.
  destruct H as [H12 H3].
  apply andb_true_iff in H12.
  destruct H12 as [H1 H2].
  repeat split; auto.
Qed.

End CoqLoad_f1c79f4717b5.
