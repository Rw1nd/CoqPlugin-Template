(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_cont_call_Kstop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0279a8a55bd0.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_cont_call_Kstop_inv:
  forall tret,
    wt_cont_call Kstop tret ->
    tret = Xint.
Proof.
  intros tret H.
  inversion H; subst; auto.
Qed.

End CoqLoad_0279a8a55bd0.
