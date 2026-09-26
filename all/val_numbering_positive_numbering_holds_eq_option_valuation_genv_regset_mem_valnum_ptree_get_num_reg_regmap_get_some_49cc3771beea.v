(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_reg_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_49cc3771beea.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma numbering_holds_reg_inv :
  forall valu ge sp rs m n r v,
  numbering_holds valu ge sp rs m n ->
  PTree.get r n.(num_reg) = Some v ->
  rs # r = valu v.
Proof.
  intros valu ge sp rs m n r v Hholds Hget.
  destruct Hholds as [_ _ Hholds_reg].
  apply Hholds_reg.
  exact Hget.
Qed.

End CoqLoad_49cc3771beea.
