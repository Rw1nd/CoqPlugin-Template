(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: wf_numbering_eqs_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c24eaef28bf.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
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

End CoqLoad_0c24eaef28bf.
