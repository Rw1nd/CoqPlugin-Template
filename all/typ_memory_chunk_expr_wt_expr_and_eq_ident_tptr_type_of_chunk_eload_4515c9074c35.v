(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_expr_Eload_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4515c9074c35.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_expr_Eload_inv:
  forall env chunk a t,
    wt_expr env (Eload chunk a) t ->
    wt_expr env a Tptr /\ t = type_of_chunk chunk.
Proof.
  intros env chunk a t H.
  inversion H; subst.
  auto.
Qed.

End CoqLoad_4515c9074c35.
