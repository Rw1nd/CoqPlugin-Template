(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: wf_numbering_val_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_986e3ec9a119.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma wf_numbering_val_inv :
  forall n r v,
  wf_numbering n ->
  In r (PMap.get v n.(num_val)) ->
  PTree.get r n.(num_reg) = Some v.
Proof.
  intros n r v Hwf Hin.
  destruct Hwf as [_ _ Hwf_val].
  apply Hwf_val.
  exact Hin.
Qed.

End CoqLoad_986e3ec9a119.
