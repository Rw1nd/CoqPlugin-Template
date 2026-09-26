(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: wf_numbering_reg_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fdc9c571762d.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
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

End CoqLoad_fdc9c571762d.
