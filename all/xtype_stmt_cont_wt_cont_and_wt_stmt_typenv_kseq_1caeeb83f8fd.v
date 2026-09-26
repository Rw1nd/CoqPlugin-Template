(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_cont_Kseq_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1caeeb83f8fd.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_cont_Kseq_inv:
  forall env tret s k,
    wt_cont env tret (Kseq s k) ->
    wt_stmt env tret s /\ wt_cont env tret k.
Proof.
  intros env tret s k H.
  inversion H; subst.
  - split; auto.
  - inversion H0.
Qed.

End CoqLoad_1caeeb83f8fd.
