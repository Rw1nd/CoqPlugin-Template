(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regs_lessdef_optget_same_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_423329e30259.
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

Lemma regs_lessdef_optget:
  forall (or0 : option reg) dfl1 dfl2 rs1 rs2,
  regs_lessdef rs1 rs2 ->
  Val.lessdef dfl1 dfl2 ->
  Val.lessdef (regmap_optget val or0 dfl1 rs1)
              (regmap_optget val or0 dfl2 rs2).
Proof.
  intros or0 dfl1 dfl2 rs1 rs2 Hrs Hd.
  destruct or0 as [r | ].
  - simpl. apply Hrs.
  - simpl. exact Hd.
Qed.


(* Extracted target lemma. *)
Lemma regs_lessdef_optget_same_default:
  forall (or0 : option reg) dfl rs1 rs2,
  regs_lessdef rs1 rs2 ->
  Val.lessdef (regmap_optget val or0 dfl rs1)
              (regmap_optget val or0 dfl rs2).
Proof.
  intros.
  eapply regs_lessdef_optget; eauto using Val.lessdef_refl.
Qed.

End CoqLoad_423329e30259.
