(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_num_val_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b754f40c60f4.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma wf_numbering_val_inv :
  forall n r v,
  wf_numbering n ->
  In r (PMap.get v n.(num_val)) ->
  PTree.get r n.(num_reg) = Some v.
Proof.
  intros n r v Hwf Hin.
  destruct Hwf as [_ _ Hwf_val].
  apply Hwf_val.
  exact Hin.
Qed.

Lemma numbering_holds_num_val_reg :
  forall valu ge sp rs m n r v,
  numbering_holds valu ge sp rs m n ->
  In r (PMap.get v n.(num_val)) ->
  PTree.get r n.(num_reg) = Some v.
Proof.
  intros valu ge sp rs m n r v Hholds Hin.
  destruct Hholds as [Hwf _ _].
  eapply wf_numbering_val_inv; eauto.
Qed.

Lemma numbering_holds_num_val :
  forall valu ge sp rs m n r v,
  numbering_holds valu ge sp rs m n ->
  In r (PMap.get v n.(num_val)) ->
  rs # r = valu v.
Proof.
  intros valu ge sp rs m n r v Hholds Hin.
  pose proof
    (numbering_holds_num_val_reg
      valu ge sp rs m n r v Hholds Hin) as Hget.
  destruct Hholds as [_ _ Hholds_reg].
  apply Hholds_reg.
  exact Hget.
Qed.


(* Extracted target lemma. *)
Lemma numbering_holds_num_val_same :
  forall valu ge sp rs m n r1 r2 v,
  numbering_holds valu ge sp rs m n ->
  In r1 (PMap.get v n.(num_val)) ->
  In r2 (PMap.get v n.(num_val)) ->
  rs # r1 = rs # r2.
Proof.
  intros valu ge sp rs m n r1 r2 v Hholds Hin1 Hin2.
  pose proof (numbering_holds_num_val valu ge sp rs m n r1 v Hholds Hin1) as H1.
  pose proof (numbering_holds_num_val valu ge sp rs m n r2 v Hholds Hin2) as H2.
  rewrite H1.
  rewrite H2.
  reflexivity.
Qed.

End CoqLoad_b754f40c60f4.
