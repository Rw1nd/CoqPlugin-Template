(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_stmt_label
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5812d7931812.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_stmt_label:
  forall tret e lbl s,
    type_stmt tret e (Slabel lbl s) = type_stmt tret e s.
Proof.
  reflexivity.
Qed.

End CoqLoad_5812d7931812.
