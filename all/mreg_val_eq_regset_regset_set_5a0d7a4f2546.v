(* Source: extracted_lemmas-gpt/compcert/compcert_8_backend_Mach.v
   Target lemma: regset_gss
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5a0d7a4f2546.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Globalenvs.

From compcert Require Import Events.

From compcert Require Import Smallstep.

From compcert Require Import Op.

From compcert Require Import Locations.

From compcert Require Import Conventions.

From compcert Require Stacklayout.

Definition label := positive.

Inductive instruction : Type :=
  | Mgetstack : ptrofs -> typ -> mreg -> instruction
  | Msetstack : mreg -> ptrofs -> typ -> instruction
  | Mgetparam : ptrofs -> typ -> mreg -> instruction
  | Mop : operation -> list mreg -> mreg -> instruction
  | Mload : memory_chunk -> addressing -> list mreg -> mreg -> instruction
  | Mstore : memory_chunk -> addressing -> list mreg -> mreg -> instruction
  | Mcall : signature -> mreg + ident -> instruction
  | Mtailcall : signature -> mreg + ident -> instruction
  | Mbuiltin :
      external_function ->
      list (builtin_arg mreg) -> builtin_res mreg -> instruction
  | Mlabel : label -> instruction
  | Mgoto : label -> instruction
  | Mcond : condition -> list mreg -> label -> instruction
  | Mjumptable : mreg -> list label -> instruction
  | Mreturn : instruction.

Definition code := list instruction.

Record function : Type :=
  mkfunction {
    fn_sig : signature;
    fn_code : code;
    fn_stacksize : Z;
    fn_link_ofs : ptrofs;
    fn_retaddr_ofs : ptrofs
  }.

Definition fundef := AST.fundef function.

Definition program := AST.program fundef unit.

Definition genv := Genv.t fundef unit.

Definition regset := mreg -> val.

Definition regset_init (v : val) : regset :=
  fun _ => v.

Definition regset_set (r : mreg) (v : val) (rs : regset) : regset :=
  fun r' =>
    match mreg_eq r' r with
    | left _ => v
    | right _ => rs r'
    end.


(* Extracted target lemma. *)
Lemma regset_gss :
  forall r v rs,
    regset_set r v rs r = v.
Proof.
  intros r v rs.
  unfold regset_set.
  destruct (mreg_eq r r) as [E | N]; try reflexivity.
  exfalso; apply N; reflexivity.
Qed.

End CoqLoad_5a0d7a4f2546.
