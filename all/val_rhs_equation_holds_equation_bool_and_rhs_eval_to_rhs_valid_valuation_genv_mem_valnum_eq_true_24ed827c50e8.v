(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: equation_holds_strict_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_24ed827c50e8.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma equation_holds_strict_inv :
  forall valu ge sp m l r,
  equation_holds valu ge sp m (Eq l true r) ->
  rhs_eval_to valu ge sp m r (valu l) /\ rhs_valid valu ge sp r.
Proof.
  intros valu ge sp m l r H.
  inversion H; subst.
  split; assumption.
Qed.

End CoqLoad_24ed827c50e8.
