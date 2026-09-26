(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: compat_rhs_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_66142a30a21e.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma compat_rhs_sound :
  forall r1 r2,
  compat_rhs r1 r2 = true ->
  rhs_compat r1 r2.
Proof.
  intros r1 r2 H.
  destruct r1 as [op1 vl1 | chunk1 addr1 vl1 p1 | bf1 args1];
  destruct r2 as [op2 vl2 | chunk2 addr2 vl2 p2 | bf2 args2];
  simpl in H; try discriminate.
  - destruct (eq_operation op1 op2) as [Hop|Hop]; simpl in H; try discriminate.
    destruct (eq_list_valnum vl1 vl2) as [Hvl|Hvl]; simpl in H; try discriminate.
    subst. constructor.
  - destruct (chunk_eq chunk1 chunk2) as [Hchunk|Hchunk]; simpl in H; try discriminate.
    destruct (eq_addressing addr1 addr2) as [Haddr|Haddr]; simpl in H; try discriminate.
    destruct (eq_list_valnum vl1 vl2) as [Hvl|Hvl]; simpl in H; try discriminate.
    subst. constructor.
  - destruct (eq_builtin_function bf1 bf2) as [Hbf|Hbf]; simpl in H; try discriminate.
    destruct (list_eq_dec (eq_builtin_arg eq_valnum) args1 args2) as [Hargs|Hargs];
      simpl in H; try discriminate.
    subst. constructor.
Qed.

Lemma compat_rhs_complete :
  forall r1 r2,
  rhs_compat r1 r2 ->
  compat_rhs r1 r2 = true.
Proof.
  intros r1 r2 H.
  inversion H; subst; simpl.
  - destruct (eq_operation op op) as [Hop|Hop]; simpl.
    + destruct (eq_list_valnum vl vl) as [Hvl|Hvl]; simpl.
      * reflexivity.
      * exfalso; apply Hvl; reflexivity.
    + exfalso; apply Hop; reflexivity.
  - destruct (chunk_eq chunk chunk) as [Hchunk|Hchunk]; simpl.
    + destruct (eq_addressing addr addr) as [Haddr|Haddr]; simpl.
      * destruct (eq_list_valnum vl vl) as [Hvl|Hvl]; simpl.
        -- reflexivity.
        -- exfalso; apply Hvl; reflexivity.
      * exfalso; apply Haddr; reflexivity.
    + exfalso; apply Hchunk; reflexivity.
  - destruct (eq_builtin_function bf bf) as [Hbf|Hbf]; simpl.
    + destruct (list_eq_dec (eq_builtin_arg eq_valnum) args args) as [Hargs|Hargs];
        simpl.
      * reflexivity.
      * exfalso; apply Hargs; reflexivity.
    + exfalso; apply Hbf; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma compat_rhs_spec :
  forall r1 r2,
  compat_rhs r1 r2 = true <-> rhs_compat r1 r2.
Proof.
  split.
  - apply compat_rhs_sound.
  - apply compat_rhs_complete.
Qed.

End CoqLoad_66142a30a21e.
