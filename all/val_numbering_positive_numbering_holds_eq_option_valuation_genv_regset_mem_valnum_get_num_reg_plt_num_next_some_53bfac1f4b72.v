(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_reg_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_53bfac1f4b72.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma wf_numbering_reg_inv :
  forall n r v,
  wf_numbering n ->
  PTree.get r n.(num_reg) = Some v ->
  Plt v n.(num_next).
Proof.
  intros n r v Hwf Hget.
  destruct Hwf as [_ Hwf_reg _].
  exact (Hwf_reg r v Hget).
Qed.


(* Extracted target lemma. *)
Lemma numbering_holds_reg_lt :
  forall valu ge sp rs m n r v,
  numbering_holds valu ge sp rs m n ->
  PTree.get r n.(num_reg) = Some v ->
  Plt v n.(num_next).
Proof.
  intros valu ge sp rs m n r v Hholds Hget.
  destruct Hholds as [Hwf _ _].
  eapply wf_numbering_reg_inv; eauto.
Qed.

End CoqLoad_53bfac1f4b72.
