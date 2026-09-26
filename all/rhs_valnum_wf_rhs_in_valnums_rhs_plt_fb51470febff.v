(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: wf_rhs_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fb51470febff.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma wf_rhs_in :
  forall next r v,
  wf_rhs next r ->
  In v (valnums_rhs r) ->
  Plt v next.
Proof.
  intros next r v Hwf Hin.
  unfold wf_rhs in Hwf.
  apply Hwf.
  exact Hin.
Qed.

End CoqLoad_fb51470febff.
