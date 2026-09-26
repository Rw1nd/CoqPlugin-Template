(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: wf_equation_lhs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_01bca7af59da.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma wf_equation_lhs :
  forall next l strict r,
  wf_equation next (Eq l strict r) ->
  Plt l next.
Proof.
  intros next l strict r H.
  simpl in H.
  destruct H as [H _].
  exact H.
Qed.

End CoqLoad_01bca7af59da.
