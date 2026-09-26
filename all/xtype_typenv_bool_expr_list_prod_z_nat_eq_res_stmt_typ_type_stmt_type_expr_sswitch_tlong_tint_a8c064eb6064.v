(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_stmt_switch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a8c064eb6064.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_stmt_switch:
  forall tret e sz a tbl dfl,
    type_stmt tret e (Sswitch sz a tbl dfl) =
    type_expr e a (if sz then Tlong else Tint).
Proof.
  reflexivity.
Qed.

End CoqLoad_a8c064eb6064.
