(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: wf_equation_rhs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c5b57ad52e2.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma wf_equation_rhs :
  forall next l strict r,
  wf_equation next (Eq l strict r) ->
  wf_rhs next r.
Proof.
  intros next l strict r H.
  simpl in H.
  destruct H as [_ H].
  exact H.
Qed.

End CoqLoad_7c5b57ad52e2.
