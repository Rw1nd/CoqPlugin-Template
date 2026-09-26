(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: combine_comparison_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5e4ba4cbc983.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma combine_comparison_neq :
  forall c x y,
  x <> y ->
  combine_comparison c x y = None.
Proof.
  intros c x y Hneq.
  unfold combine_comparison, eq_valnum.
  destruct (peq x y) as [Heq|Hne].
  - contradiction.
  - reflexivity.
Qed.

End CoqLoad_5e4ba4cbc983.
