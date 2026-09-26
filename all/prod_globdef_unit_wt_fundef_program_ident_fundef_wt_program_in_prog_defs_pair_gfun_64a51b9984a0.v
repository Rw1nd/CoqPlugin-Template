(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_program_lookup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_64a51b9984a0.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_program_lookup:
  forall p i f,
    wt_program p ->
    In (i, Gfun f) (prog_defs p) ->
    wt_fundef f.
Proof.
  intros p i f Hprog Hin.
  unfold wt_program in Hprog.
  eauto.
Qed.

End CoqLoad_64a51b9984a0.
