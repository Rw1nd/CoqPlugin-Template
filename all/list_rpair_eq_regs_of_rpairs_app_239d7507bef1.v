(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_regs_of_rpairs_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_239d7507bef1.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_regs_of_rpairs_app :
  forall (A: Type) (l1 l2: list (rpair A)),
  regs_of_rpairs (l1 ++ l2) = regs_of_rpairs l1 ++ regs_of_rpairs l2.
Proof.
  induction l1 as [|rp l1 IH]; intros l2; simpl.
  - reflexivity.
  - destruct rp; simpl; rewrite IH; reflexivity.
Qed.

End CoqLoad_239d7507bef1.
