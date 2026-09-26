(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_Sstore_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fb5b65b227d0.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_stmt_Sstore_inv:
  forall env tret chunk a1 a2,
    wt_stmt env tret (Sstore chunk a1 a2) ->
    wt_expr env a1 Tptr /\ wt_expr env a2 (type_of_chunk chunk).
Proof.
  intros env tret chunk a1 a2 H.
  inversion H; subst.
  auto.
Qed.

End CoqLoad_fb5b65b227d0.
