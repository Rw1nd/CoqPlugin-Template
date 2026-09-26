(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: compat_rhs_load_any_p
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_442a4bcdeb05.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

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
Lemma compat_rhs_load_any_p :
  forall chunk addr vl p1 p2,
  compat_rhs (Load chunk addr vl p1) (Load chunk addr vl p2) = true.
Proof.
  intros.
  apply compat_rhs_complete.
  constructor.
Qed.

End CoqLoad_442a4bcdeb05.
