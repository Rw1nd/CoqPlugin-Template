(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regmap_get_setres_non_BR
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a12d5fc69807.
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
Lemma regmap_get_setres_non_BR:
  forall (A : Type) (res : builtin_res reg) (v : A) (rs : PMap.t A) (r : reg),
  match res with
  | BR _ => True
  | _ => PMap.get r (regmap_setres A res v rs) = PMap.get r rs
  end.
Proof.
  intros.
  destruct res; simpl; auto.
Qed.

End CoqLoad_a12d5fc69807.
