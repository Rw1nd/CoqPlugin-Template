(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divfs_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_80bbf99d65fb.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divfs_default:
  forall e1 e2,
    (match divfs_match e2 with
     | divfs_case1 _ => False
     | divfs_default _ => True
     end) ->
    divfs e1 e2 = Eop Odivfs (e1 ::: e2 ::: Enil).
Proof.
  intros e1 e2 H.
  unfold divfs.
  destruct (divfs_match e2); simpl in H.
  contradiction.
  reflexivity.
Qed.

End CoqLoad_80bbf99d65fb.
