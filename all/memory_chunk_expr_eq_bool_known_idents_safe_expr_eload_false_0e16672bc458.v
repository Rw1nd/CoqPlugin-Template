(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_safe_expr_load_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0e16672bc458.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_safe_expr_load_false:
  forall ki chunk a,
    safe_expr ki (Eload chunk a) = false.
Proof.
  reflexivity.
Qed.

End CoqLoad_0e16672bc458.
