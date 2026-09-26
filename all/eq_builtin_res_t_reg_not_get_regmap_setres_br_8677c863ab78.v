(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regmap_get_setres_BR_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8677c863ab78.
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
Lemma regmap_get_setres_BR_other:
  forall (A : Type) (rs : PMap.t A) (r1 r2 : reg) (v : A),
  r1 <> r2 ->
  PMap.get r1 (regmap_setres A (BR r2) v rs) = PMap.get r1 rs.
Proof.
  intros.
  simpl.
  apply PMap.gso.
  auto.
Qed.

End CoqLoad_8677c863ab78.
