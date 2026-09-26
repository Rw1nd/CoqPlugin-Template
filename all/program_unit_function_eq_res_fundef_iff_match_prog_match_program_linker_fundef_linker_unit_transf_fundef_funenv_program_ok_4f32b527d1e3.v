(* Source: extracted_lemmas-gpt/compcert/compcert_31_backend_Inliningproof.v
   Target lemma: match_prog_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4f32b527d1e3.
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

Definition measure (S : _) : Z :=
  match S with
  | State _ _ _ _ _ _ => 1%Z
  | Callstate _ _ _ _ => 0%Z
  | Returnstate _ _ _ => 0%Z
  end.

Definition match_prog (prog tprog : _) : Prop :=
  match_program
    (fun cunit f tf => transf_fundef (funenv_program cunit) f = OK tf) eq
    prog tprog.


(* Extracted target lemma. *)
Lemma match_prog_unfold:
  forall prog tprog,
    match_prog prog tprog <->
    match_program
      (fun cunit f tf => transf_fundef (funenv_program cunit) f = OK tf)
      eq prog tprog.
Proof.
  intros. unfold match_prog. tauto.
Qed.

End CoqLoad_4f32b527d1e3.
