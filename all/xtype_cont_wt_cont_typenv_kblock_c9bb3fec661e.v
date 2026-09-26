(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_cont_Kblock_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9bb3fec661e.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_cont_Kblock_inv:
  forall env tret k,
    wt_cont env tret (Kblock k) ->
    wt_cont env tret k.
Proof.
  intros env tret k H.
  inversion H; subst.
  - auto.
  - inversion H0.
Qed.

End CoqLoad_c9bb3fec661e.
