(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_eq_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_64facd06d55b.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma numbering_holds_eq_inv :
  forall valu ge sp rs m n e,
  numbering_holds valu ge sp rs m n ->
  In e n.(num_eqs) ->
  equation_holds valu ge sp m e.
Proof.
  intros valu ge sp rs m n e Hholds Hin.
  destruct Hholds as [_ Hholds_eq _].
  apply Hholds_eq.
  exact Hin.
Qed.

End CoqLoad_64facd06d55b.
