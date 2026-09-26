(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regmap_optset_commut
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_08835ef18e24.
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

Lemma regmap_get_set_commut:
  forall (A : Type) (rs : PMap.t A) (r1 r2 r : reg) (v1 v2 : A),
  r1 <> r2 ->
  PMap.get r (PMap.set r1 v1 (PMap.set r2 v2 rs)) =
  PMap.get r (PMap.set r2 v2 (PMap.set r1 v1 rs)).
Proof.
  intros A rs r1 r2 r v1 v2 Hneq.
  destruct (peq r r1) as [E1 | NE1].
  - subst.
    rewrite PMap.gss.
    rewrite PMap.gso by auto.
    rewrite PMap.gss.
    reflexivity.
  - destruct (peq r r2) as [E2 | NE2].
    + subst.
      rewrite PMap.gso by congruence.
      rewrite PMap.gss.
      rewrite PMap.gss.
      reflexivity.
    + repeat rewrite PMap.gso by auto.
      reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma regmap_optset_commut:
  forall (A : Type) (rs : PMap.t A) (r1 r2 r : reg) (v1 v2 : A),
  r1 <> r2 ->
  PMap.get r
    (regmap_optset A (Some r1) v1 (regmap_optset A (Some r2) v2 rs)) =
  PMap.get r
    (regmap_optset A (Some r2) v2 (regmap_optset A (Some r1) v1 rs)).
Proof.
  intros.
  simpl.
  apply regmap_get_set_commut.
  auto.
Qed.

End CoqLoad_08835ef18e24.
