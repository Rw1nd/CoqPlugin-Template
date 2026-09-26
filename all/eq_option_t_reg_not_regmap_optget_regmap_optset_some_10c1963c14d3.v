(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regmap_optget_optset_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_10c1963c14d3.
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
Lemma regmap_optget_optset_other:
  forall (A : Type) (rs : PMap.t A) (r1 r2 : reg) (dfl v : A),
  r1 <> r2 ->
  regmap_optget A (Some r1) dfl (regmap_optset A (Some r2) v rs) =
  regmap_optget A (Some r1) dfl rs.
Proof.
  intros.
  simpl.
  apply PMap.gso.
  auto.
Qed.

End CoqLoad_10c1963c14d3.
