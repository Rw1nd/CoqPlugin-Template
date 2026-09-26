(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regmap_optget_optset_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_16fa09c9efa1.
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


(* Extracted target lemma. *)
Lemma regmap_optget_optset_same:
  forall (A : Type) (or0 : option reg) (dfl v : A) (rs : PMap.t A),
  regmap_optget A or0 dfl (regmap_optset A or0 v rs) =
  match or0 with
  | None => dfl
  | Some _ => v
  end.
Proof.
  intros.
  destruct or0 as [r | ].
  - simpl. apply PMap.gss.
  - reflexivity.
Qed.

End CoqLoad_16fa09c9efa1.
