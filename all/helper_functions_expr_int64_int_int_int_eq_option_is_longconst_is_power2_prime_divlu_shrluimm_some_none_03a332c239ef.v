(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divlu_power2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_03a332c239ef.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divlu_power2:
  forall {hf: helper_functions} e1 e2 n2 (l: int),
    is_longconst e2 = Some n2 ->
    is_longconst e1 = None ->
    Int64.is_power2' n2 = Some l ->
    divlu e1 e2 = shrluimm e1 l.
Proof.
  intros.
  unfold divlu.
  rewrite H, H0, H1.
  reflexivity.
Qed.

End CoqLoad_03a332c239ef.
