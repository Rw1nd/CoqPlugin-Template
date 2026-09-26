(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_mods_const_const_nonzero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_93ad15232501.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_mods_const_const_nonzero:
  forall e1 e2 n1 n2,
    is_intconst e2 = Some n2 ->
    is_intconst e1 = Some n1 ->
    Int.eq n2 Int.zero = false ->
    mods e1 e2 = Eop (Ointconst (Int.mods n1 n2)) Enil.
Proof.
  intros.
  unfold mods.
  rewrite H, H0, H1.
  reflexivity.
Qed.

End CoqLoad_93ad15232501.
