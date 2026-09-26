(* Source: extracted_lemmas-gpt/compcert/compcert_31_backend_Inliningproof.v
   Target lemma: match_globalenvs_function_image
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9192c57d9809.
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

Inductive match_globalenvs (prog : program) (meminj : meminj) (bound : block) : Prop :=
  | mk_match_globalenvs :
      (forall b, Plt b bound -> meminj b = Some (b, 0)) ->
      (forall b1 b2 delta,
         meminj b1 = Some (b2, delta) -> Plt b2 bound -> b1 = b2) ->
      (forall id b,
         Genv.find_symbol (Genv.globalenv prog) id = Some b -> Plt b bound) ->
      (forall b fd,
         Genv.find_funct_ptr (Genv.globalenv prog) b = Some fd -> Plt b bound) ->
      (forall b gv,
         Genv.find_var_info (Genv.globalenv prog) b = Some gv -> Plt b bound) ->
      match_globalenvs prog meminj bound.

Lemma match_globalenvs_image:
  forall prog F bound b1 b2 delta,
    match_globalenvs prog F bound ->
    F b1 = Some (b2, delta) ->
    Plt b2 bound ->
    b1 = b2.
Proof.
  intros prog F bound b1 b2 delta H Hmap Hlt.
  inversion H; subst.
  eauto.
Qed.

Lemma match_globalenvs_functions:
  forall prog F bound b fd,
    match_globalenvs prog F bound ->
    Genv.find_funct_ptr (Genv.globalenv prog) b = Some fd ->
    Plt b bound.
Proof.
  intros prog F bound b fd H Hfun.
  inversion H; subst.
  eauto.
Qed.


(* Extracted target lemma. *)
Lemma match_globalenvs_function_image:
  forall prog F bound b1 b2 delta fd,
    match_globalenvs prog F bound ->
    F b1 = Some (b2, delta) ->
    Genv.find_funct_ptr (Genv.globalenv prog) b2 = Some fd ->
    b1 = b2.
Proof.
  intros prog F bound b1 b2 delta fd H Hmap Hfun.
  eapply match_globalenvs_image; eauto.
  eapply match_globalenvs_functions; eauto.
Qed.

End CoqLoad_9192c57d9809.
