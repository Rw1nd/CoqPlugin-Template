(* Source: extracted_lemmas-gpt/compcert/compcert_22_backend_SplitLongproof.v
   Target lemma: helper_functions_declared_umulh_smulh_distinct
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb2fa5ff6422.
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

Lemma helper_declared_unique :
  forall F V (p : AST.program (AST.fundef F) V) id name1 sg1 name2 sg2,
    helper_declared p id name1 sg1 ->
    helper_declared p id name2 sg2 ->
    name1 = name2 /\ sg1 = sg2.
Proof.
  intros F V p id name1 sg1 name2 sg2 H1 H2.
  unfold helper_declared in *.
  split; congruence.
Qed.

Lemma helper_declared_ids_distinct :
  forall F V (p : AST.program (AST.fundef F) V)
         id1 name1 sg1 id2 name2 sg2,
    helper_declared p id1 name1 sg1 ->
    helper_declared p id2 name2 sg2 ->
    name1 <> name2 \/ sg1 <> sg2 ->
    id1 <> id2.
Proof.
  intros F V p id1 name1 sg1 id2 name2 sg2 H1 H2 Hneq Heq.
  subst id2.
  destruct (helper_declared_unique F V p id1 name1 sg1 name2 sg2 H1 H2) as [A B].
  destruct Hneq as [Hneq | Hneq]; congruence.
Qed.

Lemma helper_functions_declared_umulh :
  forall F V (p : AST.program (AST.fundef F) V) (hf : helper_functions),
    helper_functions_declared p hf ->
    helper_declared p i64_umulh "__compcert_i64_umulh" sig_ll_l.
Proof.
  intros F V p hf H.
  unfold helper_functions_declared in H.
  tauto.
Qed.

Lemma helper_functions_declared_smulh :
  forall F V (p : AST.program (AST.fundef F) V) (hf : helper_functions),
    helper_functions_declared p hf ->
    helper_declared p i64_smulh "__compcert_i64_smulh" sig_ll_l.
Proof.
  intros F V p hf H.
  unfold helper_functions_declared in H.
  tauto.
Qed.


(* Extracted target lemma. *)
Lemma helper_functions_declared_umulh_smulh_distinct :
  forall F V (p : AST.program (AST.fundef F) V) (hf : helper_functions),
    helper_functions_declared p hf ->
    i64_umulh <> i64_smulh.
Proof.
  intros F V p hf Hdecl.
  eapply helper_declared_ids_distinct.
  - apply helper_functions_declared_umulh; exact Hdecl.
  - apply helper_functions_declared_smulh; exact Hdecl.
  - left; discriminate.
Qed.

End CoqLoad_eb2fa5ff6422.
