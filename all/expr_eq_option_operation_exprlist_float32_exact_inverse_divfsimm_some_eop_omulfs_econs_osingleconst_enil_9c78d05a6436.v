(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divfsimm_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9c78d05a6436.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divfsimm_some:
  forall e n n',
    Float32.exact_inverse n = Some n' ->
    divfsimm e n = Eop Omulfs (e ::: Eop (Osingleconst n') Enil ::: Enil).
Proof.
  intros.
  unfold divfsimm.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_9c78d05a6436.
