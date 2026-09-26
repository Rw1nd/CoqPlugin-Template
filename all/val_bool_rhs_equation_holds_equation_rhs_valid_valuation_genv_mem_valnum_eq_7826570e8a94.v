(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: equation_holds_valid
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7826570e8a94.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma equation_holds_valid :
  forall valu ge sp m l strict r,
  equation_holds valu ge sp m (Eq l strict r) ->
  rhs_valid valu ge sp r.
Proof.
  intros valu ge sp m l strict r H.
  inversion H; subst; assumption.
Qed.

End CoqLoad_7826570e8a94.
