(* Source: extracted_lemmas-gpt/compcert/compcert_22_backend_SplitLongproof.v
   Target lemma: binary_constructor_sound_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8bf6f90a344c.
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


(* Extracted target lemma. *)
Lemma binary_constructor_sound_intro :
  forall (cstr : CminorSel.expr -> CminorSel.expr -> CminorSel.expr)
         (sem : val -> val -> val),
    (forall le a x b y,
       eval_expr ge sp e m le a x ->
       eval_expr ge sp e m le b y ->
       exists v,
         eval_expr ge sp e m le (cstr a b) v /\
         Val.lessdef (sem x y) v) ->
    @binary_constructor_sound ge sp e m cstr sem.
Proof.
  intros cstr sem H.
  unfold binary_constructor_sound.
  exact H.
Qed.

End ConstructorSoundLemmas.
End CoqLoad_8bf6f90a344c.
