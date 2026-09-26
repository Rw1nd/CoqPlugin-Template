(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: regmap_optset_get
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a9db528d4cf3.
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
Lemma regmap_optset_get:
  forall (A : Type) (or0 : option reg) (v : A) (rs : PMap.t A) (r : reg),
  PMap.get r (regmap_optset A or0 v rs) =
  match or0 with
  | None => PMap.get r rs
  | Some r' => if peq r r' then v else PMap.get r rs
  end.
Proof.
  intros.
  destruct or0 as [r' | ].
  - simpl.
    destruct (peq r r') as [E | NE].
    + subst. rewrite PMap.gss. reflexivity.
    + rewrite PMap.gso by auto. reflexivity.
  - reflexivity.
Qed.

End CoqLoad_a9db528d4cf3.
