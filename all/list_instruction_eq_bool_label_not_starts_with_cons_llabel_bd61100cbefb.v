(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_starts_with_label_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bd61100cbefb.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Maps Ordered Errors Lattice Kildall.

From compcert Require Import AST Op Locations LTL Linear.

From compcert Require Import Linearize.

From Coq Require Import List String.

Import Linearize.

Import ListNotations.

Definition linz_linear_is_label (i : Linear.instruction) : bool :=
  match i with
  | Linear.Llabel _ => true
  | _ => false
  end.


(* Extracted target lemma. *)
Lemma linz_starts_with_label_neq :
  forall lbl1 lbl2 k,
    lbl1 <> lbl2 ->
    starts_with lbl1 (Linear.Llabel lbl2 :: k) = starts_with lbl1 k.
Proof.
  intros lbl1 lbl2 k Hneq.
  simpl.
  destruct (peq lbl1 lbl2); congruence.
Qed.

End CoqLoad_bd61100cbefb.
