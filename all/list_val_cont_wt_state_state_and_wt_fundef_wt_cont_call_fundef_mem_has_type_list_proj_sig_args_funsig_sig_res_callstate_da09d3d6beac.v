(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_state_call_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_da09d3d6beac.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_state_call_inv:
  forall fd args k m,
    wt_state (Callstate fd args k m) ->
    wt_fundef fd /\
    Val.has_type_list args (proj_sig_args (funsig fd)) /\
    wt_cont_call k (funsig fd).(sig_res).
Proof.
  intros fd args k m H.
  inversion H; subst.
  repeat split; auto.
Qed.

End CoqLoad_da09d3d6beac.
