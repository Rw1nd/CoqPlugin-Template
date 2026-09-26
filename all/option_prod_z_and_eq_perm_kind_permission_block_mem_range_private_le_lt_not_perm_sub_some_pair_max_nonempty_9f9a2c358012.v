(* Source: extracted_lemmas-gpt/compcert/compcert_31_backend_Inliningproof.v
   Target lemma: range_private_not_mapped
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9f9a2c358012.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking Values Memory Globalenvs Events Smallstep.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining Inliningspec.

Require Import Lia.

Open Scope Z_scope.

Definition val_reg_charact (F ctx rs' v r : _) : Prop :=
  (Plt ctx.(mreg) r /\ v = Vundef) \/
  (Ple r ctx.(mreg) /\ Val.inject F v (rs' # (sreg ctx r))).

Definition agree_regs (F ctx rs rs' : _) : Prop :=
  (forall r, Ple r ctx.(mreg) -> Val.inject F (rs # r) (rs' # (sreg ctx r))) /\
  (forall r, Plt ctx.(mreg) r -> rs # r = Vundef).

Definition loc_private (F m m' sp ofs : _) : Prop :=
  Mem.perm m' sp ofs Cur Freeable /\
  (forall b delta,
     F b = Some (sp, delta) ->
     ~ Mem.perm m b (ofs - delta) Max Nonempty).

Definition range_private (F m m' sp lo hi : _) : Prop :=
  forall ofs, lo <= ofs < hi -> loc_private F m m' sp ofs.

Lemma loc_private_not_mapped:
  forall F m m' sp ofs b delta,
    loc_private F m m' sp ofs ->
    F b = Some (sp, delta) ->
    ~ Mem.perm m b (ofs - delta) Max Nonempty.
Proof.
  intros F m m' sp ofs b delta H Hmap.
  destruct H as [Hperm Hno].
  eauto.
Qed.


(* Extracted target lemma. *)
Lemma range_private_not_mapped:
  forall F m m' sp lo hi ofs b delta,
    range_private F m m' sp lo hi ->
    lo <= ofs < hi ->
    F b = Some (sp, delta) ->
    ~ Mem.perm m b (ofs - delta) Max Nonempty.
Proof.
  intros F m m' sp lo hi ofs b delta H Hrange Hmap.
  eapply loc_private_not_mapped; eauto.
Qed.

End CoqLoad_9f9a2c358012.
