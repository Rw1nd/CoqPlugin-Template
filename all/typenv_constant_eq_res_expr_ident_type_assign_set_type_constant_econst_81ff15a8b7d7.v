(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_assign_const
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_81ff15a8b7d7.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_assign_const:
  forall e id c,
    type_assign e id (Econst c) = S.set e id (type_constant c).
Proof.
  reflexivity.
Qed.

End CoqLoad_81ff15a8b7d7.
