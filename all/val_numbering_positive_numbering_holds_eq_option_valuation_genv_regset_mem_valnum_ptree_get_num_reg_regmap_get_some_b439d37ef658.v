(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_same_valnum
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b439d37ef658.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma numbering_holds_same_valnum :
  forall valu ge sp rs m n r1 r2 v,
  numbering_holds valu ge sp rs m n ->
  PTree.get r1 n.(num_reg) = Some v ->
  PTree.get r2 n.(num_reg) = Some v ->
  rs # r1 = rs # r2.
Proof.
  intros valu ge sp rs m n r1 r2 v Hholds H1 H2.
  destruct Hholds as [_ _ Hholds_reg].
  rewrite (Hholds_reg _ _ H1).
  rewrite (Hholds_reg _ _ H2).
  reflexivity.
Qed.

End CoqLoad_b439d37ef658.
