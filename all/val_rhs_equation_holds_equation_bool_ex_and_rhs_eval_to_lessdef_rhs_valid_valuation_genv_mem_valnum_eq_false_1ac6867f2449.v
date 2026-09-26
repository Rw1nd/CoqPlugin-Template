(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: equation_holds_lessdef_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1ac6867f2449.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma equation_holds_lessdef_inv :
  forall valu ge sp m l r,
  equation_holds valu ge sp m (Eq l false r) ->
  exists v,
    rhs_eval_to valu ge sp m r v /\
    Val.lessdef v (valu l) /\
    rhs_valid valu ge sp r.
Proof.
  intros valu ge sp m l r H.
  inversion H; subst.
  exists v.
  repeat split; assumption.
Qed.

End CoqLoad_1ac6867f2449.
