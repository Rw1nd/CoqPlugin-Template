(* Source: extracted_lemmas-gpt/compcert/compcert_31_backend_Inliningproof.v
   Target lemma: range_private_subrange
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1a65ddf6e65c.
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


(* Extracted target lemma. *)
Lemma range_private_subrange:
  forall F m m' sp lo hi lo' hi',
    range_private F m m' sp lo hi ->
    lo <= lo' ->
    hi' <= hi ->
    range_private F m m' sp lo' hi'.
Proof.
  intros F m m' sp lo hi lo' hi' H Hlo Hhi.
  red; intros ofs Hofs.
  apply H.
  lia.
Qed.

End CoqLoad_1a65ddf6e65c.
