(* Source: extracted_lemmas-gpt/compcert/compcert_22_backend_SplitLongproof.v
   Target lemma: helper_functions_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_574c28f2babd.
From Coq Require Import String.

From compcert Require Import Coqlib Maps.

From compcert Require Import AST Errors Integers Floats.

From compcert Require Import Values Memory Globalenvs Builtins Events Cminor Op CminorSel.

From compcert Require Import SelectOp SelectOpproof SplitLong.

Open Scope string_scope.

Definition helper_declared {F V : Type} (p : AST.program (AST.fundef F) V)
  (id : ident) (name : string) (sg : signature) : Prop :=
  (prog_defmap p) ! id = Some (Gfun (External (EF_runtime name sg))).

Definition helper_functions_declared {F V : Type}
  (p : AST.program (AST.fundef F) V) (hf : helper_functions) : Prop :=
  helper_declared p i64_dtos "__compcert_i64_dtos" sig_f_l /\
  helper_declared p i64_dtou "__compcert_i64_dtou" sig_f_l /\
  helper_declared p i64_stod "__compcert_i64_stod" sig_l_f /\
  helper_declared p i64_utod "__compcert_i64_utod" sig_l_f /\
  helper_declared p i64_stof "__compcert_i64_stof" sig_l_s /\
  helper_declared p i64_utof "__compcert_i64_utof" sig_l_s /\
  helper_declared p i64_sdiv "__compcert_i64_sdiv" sig_ll_l /\
  helper_declared p i64_udiv "__compcert_i64_udiv" sig_ll_l /\
  helper_declared p i64_smod "__compcert_i64_smod" sig_ll_l /\
  helper_declared p i64_umod "__compcert_i64_umod" sig_ll_l /\
  helper_declared p i64_shl "__compcert_i64_shl" sig_li_l /\
  helper_declared p i64_shr "__compcert_i64_shr" sig_li_l /\
  helper_declared p i64_sar "__compcert_i64_sar" sig_li_l /\
  helper_declared p i64_umulh "__compcert_i64_umulh" sig_ll_l /\
  helper_declared p i64_smulh "__compcert_i64_smulh" sig_ll_l.

Section ConstructorSoundLemmas.

Variable prog : CminorSel.program.

Let ge := Genv.globalenv prog.

Variable sp : val.

Variable e : env.

Variable m : mem.

End ConstructorSoundLemmas.


(* Extracted target lemma. *)
Lemma helper_functions_eq :
  forall hf1 hf2 : helper_functions,
    @i64_dtos hf1 = @i64_dtos hf2 ->
    @i64_dtou hf1 = @i64_dtou hf2 ->
    @i64_stod hf1 = @i64_stod hf2 ->
    @i64_utod hf1 = @i64_utod hf2 ->
    @i64_stof hf1 = @i64_stof hf2 ->
    @i64_utof hf1 = @i64_utof hf2 ->
    @i64_sdiv hf1 = @i64_sdiv hf2 ->
    @i64_udiv hf1 = @i64_udiv hf2 ->
    @i64_smod hf1 = @i64_smod hf2 ->
    @i64_umod hf1 = @i64_umod hf2 ->
    @i64_shl hf1 = @i64_shl hf2 ->
    @i64_shr hf1 = @i64_shr hf2 ->
    @i64_sar hf1 = @i64_sar hf2 ->
    @i64_umulh hf1 = @i64_umulh hf2 ->
    @i64_smulh hf1 = @i64_smulh hf2 ->
    hf1 = hf2.
Proof.
  intros
    [a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15]
    [b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15];
    simpl; intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15.
  subst.
  reflexivity.
Qed.

End CoqLoad_574c28f2babd.
