(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_expr_const
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_23b9802bb07c.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_expr_const:
  forall e c t,
    type_expr e (Econst c) t = expect e (type_constant c) t.
Proof.
  reflexivity.
Qed.

End CoqLoad_23b9802bb07c.
