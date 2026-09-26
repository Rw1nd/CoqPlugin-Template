(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_is_intconst_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a68221efc326.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_is_intconst_other:
  forall op args,
    (forall n, op <> Ointconst n) ->
    is_intconst (Eop op args) = None.
Proof.
  intros op args H.
  destruct op; simpl; try reflexivity.
  exfalso; exact (H _ eq_refl).
Qed.

End CoqLoad_a68221efc326.
