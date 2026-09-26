(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regs_lessdef_optset_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_63fbab654238.
From Coq Require FSetAVL.

From compcert Require Import Coqlib Maps Ordered.

From compcert Require Import AST Values.

Definition reg : Type := positive.

Definition eq := peq.

Definition regmap_setres (A : Type) (res : builtin_res reg)
  (v : A) (rs : PMap.t A) : PMap.t A :=
  match res with
  | BR r => PMap.set r v rs
  | _ => rs
  end.

Definition regmap_optset (A : Type) (or : option reg)
  (v : A) (rs : PMap.t A) : PMap.t A :=
  match or with
  | None => rs
  | Some r => PMap.set r v rs
  end.

Notation "rs # r" := (PMap.get r rs) (at level 1).

Definition regs_lessdef (rs1 rs2 : PMap.t val) : Prop :=
  forall r, Val.lessdef (rs1 # r) (rs2 # r).

Definition typenv := PMap.t typ.

Definition regmap_optget (A : Type) (or : option reg)
  (dfl : A) (rs : PMap.t A) : A :=
  match or with
  | None => dfl
  | Some r => PMap.get r rs
  end.

Lemma regs_lessdef_set:
  forall rs1 rs2 r v1 v2,
  regs_lessdef rs1 rs2 ->
  Val.lessdef v1 v2 ->
  regs_lessdef (PMap.set r v1 rs1) (PMap.set r v2 rs2).
Proof.
  intros rs1 rs2 r v1 v2 Hrs Hv r'.
  destruct (peq r' r) as [E | NE].
  - subst. repeat rewrite PMap.gss. exact Hv.
  - repeat rewrite PMap.gso by auto. apply Hrs.
Qed.

Lemma regs_lessdef_optset:
  forall rs1 rs2 (or0 : option reg) v1 v2,
  regs_lessdef rs1 rs2 ->
  Val.lessdef v1 v2 ->
  regs_lessdef (regmap_optset val or0 v1 rs1) (regmap_optset val or0 v2 rs2).
Proof.
  intros rs1 rs2 or0 v1 v2 Hrs Hv.
  destruct or0 as [r | ].
  - simpl. eapply regs_lessdef_set; eauto.
  - exact Hrs.
Qed.


(* Extracted target lemma. *)
Lemma regs_lessdef_optset_same:
  forall rs1 rs2 (or0 : option reg) v,
  regs_lessdef rs1 rs2 ->
  regs_lessdef (regmap_optset val or0 v rs1) (regmap_optset val or0 v rs2).
Proof.
  intros.
  eapply regs_lessdef_optset; eauto using Val.lessdef_refl.
Qed.

End CoqLoad_63fbab654238.
