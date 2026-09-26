(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: numbering_holds_num_val_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dd799a1bf887.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma wf_numbering_reg_inv :
  forall n r v,
  wf_numbering n ->
  PTree.get r n.(num_reg) = Some v ->
  Plt v n.(num_next).
Proof.
  intros n r v Hwf Hget.
  destruct Hwf as [_ Hwf_reg _].
  exact (Hwf_reg r v Hget).
Qed.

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

Lemma numbering_holds_reg_lt :
  forall valu ge sp rs m n r v,
  numbering_holds valu ge sp rs m n ->
  PTree.get r n.(num_reg) = Some v ->
  Plt v n.(num_next).
Proof.
  intros valu ge sp rs m n r v Hholds Hget.
  destruct Hholds as [Hwf _ _].
  eapply wf_numbering_reg_inv; eauto.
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


(* Extracted target lemma. *)
Lemma numbering_holds_num_val_lt :
  forall valu ge sp rs m n r v,
  numbering_holds valu ge sp rs m n ->
  In r (PMap.get v n.(num_val)) ->
  Plt v n.(num_next).
Proof.
  intros valu ge sp rs m n r v Hholds Hin.
  eapply numbering_holds_reg_lt.
  - exact Hholds.
  - apply numbering_holds_num_val_reg with
        (valu := valu) (ge := ge) (sp := sp) (rs := rs) (m := m).
    + exact Hholds.
    + exact Hin.
Qed.

End CoqLoad_dd799a1bf887.
