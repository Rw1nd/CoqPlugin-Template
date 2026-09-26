(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_fundef_external_any
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d561f59ff212.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_fundef_external_any:
  forall ef,
    wt_fundef (External ef).
Proof.
  intro ef.
  constructor.
Qed.

End CoqLoad_d561f59ff212.
