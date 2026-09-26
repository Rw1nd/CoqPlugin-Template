(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: combine_comparison_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b26fe914c44.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma combine_comparison_some :
  forall c x y b,
  combine_comparison c x y = Some b ->
  x = y.
Proof.
  intros c x y b H.
  unfold combine_comparison, eq_valnum in H.
  destruct (peq x y) as [Heq|Hneq].
  - exact Heq.
  - discriminate.
Qed.

End CoqLoad_0b26fe914c44.
