(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_eq_wf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_df055febb938.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma wf_numbering_eqs_inv :
  forall n e,
  wf_numbering n ->
  In e n.(num_eqs) ->
  wf_equation n.(num_next) e.
Proof.
  intros n e Hwf Hin.
  destruct Hwf as [Hwf_eqs _ _].
  apply Hwf_eqs.
  exact Hin.
Qed.


(* Extracted target lemma. *)
Lemma numbering_holds_eq_wf :
  forall valu ge sp rs m n e,
  numbering_holds valu ge sp rs m n ->
  In e n.(num_eqs) ->
  wf_equation n.(num_next) e.
Proof.
  intros valu ge sp rs m n e Hholds Hin.
  destruct Hholds as [Hwf _ _].
  eapply wf_numbering_eqs_inv; eauto.
Qed.

End CoqLoad_df055febb938.
