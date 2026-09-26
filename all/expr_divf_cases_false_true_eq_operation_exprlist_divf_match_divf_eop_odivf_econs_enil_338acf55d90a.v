(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divf_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_338acf55d90a.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divf_default:
  forall e1 e2,
    (match divf_match e2 with
     | divf_case1 _ => False
     | divf_default _ => True
     end) ->
    divf e1 e2 = Eop Odivf (e1 ::: e2 ::: Enil).
Proof.
  intros e1 e2 H.
  unfold divf.
  destruct (divf_match e2); simpl in H.
  contradiction.
  reflexivity.
Qed.

End CoqLoad_338acf55d90a.
