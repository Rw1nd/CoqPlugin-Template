(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_eq_reg_lessdef
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2740d1b322ef.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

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


(* Extracted target lemma. *)
Lemma numbering_holds_eq_reg_lessdef :
  forall valu ge sp rs m n l r x,
  numbering_holds valu ge sp rs m n ->
  In (Eq l false r) n.(num_eqs) ->
  PTree.get x n.(num_reg) = Some l ->
  exists v,
    rhs_eval_to valu ge sp m r v /\
    Val.lessdef v (rs # x) /\
    rhs_valid valu ge sp r.
Proof.
  intros valu ge sp rs m n l r x Hholds Hin Hmap.
  destruct Hholds as [_ Hholds_eq Hholds_reg].
  specialize (Hholds_eq _ Hin).
  destruct (equation_holds_lessdef_inv _ _ _ _ _ _ Hholds_eq)
    as [v [Heval [Hld Hvalid]]].
  exists v.
  split.
  - exact Heval.
  - split.
    + rewrite (Hholds_reg _ _ Hmap).
      exact Hld.
    + exact Hvalid.
Qed.

End CoqLoad_2740d1b322ef.
