(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regmap_optset_shadow
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a63c5aa4e09.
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

Lemma regmap_get_set_shadow:
  forall (A : Type) (rs : PMap.t A) (r r' : reg) (v1 v2 : A),
  PMap.get r' (PMap.set r v2 (PMap.set r v1 rs)) =
  PMap.get r' (PMap.set r v2 rs).
Proof.
  intros.
  destruct (peq r' r) as [E | NE].
  - subst. repeat rewrite PMap.gss. reflexivity.
  - repeat rewrite PMap.gso by auto. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma regmap_optset_shadow:
  forall (A : Type) (rs : PMap.t A) (r r' : reg) (v1 v2 : A),
  PMap.get r' (regmap_optset A (Some r) v2 (regmap_optset A (Some r) v1 rs)) =
  PMap.get r' (regmap_optset A (Some r) v2 rs).
Proof.
  intros.
  simpl.
  apply regmap_get_set_shadow.
Qed.

End CoqLoad_3a63c5aa4e09.
