(* Source: extracted_lemmas-gpt/compcert/compcert_32_backend_Registers.v
   Target lemma: wt_regset_optset
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_50c332a4637d.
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

Definition wt_regset (te : typenv) (rs : PMap.t val) : Prop :=
  forall r, Val.has_type (rs # r) (PMap.get r te).

Lemma wt_regset_set:
  forall te rs r v,
  wt_regset te rs ->
  Val.has_type v (PMap.get r te) ->
  wt_regset te (PMap.set r v rs).
Proof.
  intros te rs r v Hwt Hv r'.
  destruct (peq r' r) as [E | NE].
  - subst. rewrite PMap.gss. exact Hv.
  - rewrite PMap.gso by auto. apply Hwt.
Qed.


(* Extracted target lemma. *)
Lemma wt_regset_optset:
  forall te rs (or0 : option reg) v,
  wt_regset te rs ->
  (match or0 with
   | None => True
   | Some r => Val.has_type v (PMap.get r te)
   end) ->
  wt_regset te (regmap_optset val or0 v rs).
Proof.
  intros te rs or0 v Hwt Hty.
  destruct or0 as [r | ].
  - simpl in *. eapply wt_regset_set; eauto.
  - exact Hwt.
Qed.

End CoqLoad_50c332a4637d.
