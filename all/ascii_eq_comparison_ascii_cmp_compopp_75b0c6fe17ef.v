(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_35_theories_Data_String.v
   Target lemma: provided_ascii_cmp_antisym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_75b0c6fe17ef.
From Coq Require Import String Program PeanoNat.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Data.Char.

Require Import ExtLib.Data.Nat.

From Coq Require Import Lia.

(* ExtLib 里用于“比较链”的中缀运算记号 `>>` 在该抽取文件中缺失，
   因而这里补一个局部定义，满足本文件后续所有关于 `comparison` 的性质证明。 *)
Definition comparison_chain (c1 c2 : comparison) : comparison :=
  match c1 with
  | Eq => c2
  | Lt => Lt
  | Gt => Gt
  end.

Infix ">>" := comparison_chain (at level 70, right associativity).

(* Coq/ExtLib 新版本移除了部分以 `deprecated_` 命名的比较函数，
   但本文件的抽取证明脚本仍以这些名字为对象。
   这里把它们作为非 deprecated 版本的别名重新引入。 *)
(* 另外，当前环境里同样缺失 `bool_cmp`，这里按标准布尔序
   false < true 定义本地版本。*)
Definition bool_cmp (l r : bool) : comparison :=
  match l, r with
  | false, false => Eq
  | false, true => Lt
  | true, false => Gt
  | true, true => Eq
  end.

Definition deprecated_bool_cmp (l r : bool) : comparison := bool_cmp l r.

Definition deprecated_ascii_cmp (l r : Ascii.ascii) : comparison :=
  match l, r with
  | Ascii.Ascii l1 l2 l3 l4 l5 l6 l7 l8,
    Ascii.Ascii r1 r2 r3 r4 r5 r6 r7 r8 =>
    deprecated_bool_cmp l1 r1 >>
    deprecated_bool_cmp l2 r2 >>
    deprecated_bool_cmp l3 r3 >>
    deprecated_bool_cmp l4 r4 >>
    deprecated_bool_cmp l5 r5 >>
    deprecated_bool_cmp l6 r6 >>
    deprecated_bool_cmp l7 r7 >>
    deprecated_bool_cmp l8 r8
  end.

Definition ascii_cmp (l r : Ascii.ascii) : comparison :=
  match l, r with
  | Ascii.Ascii l1 l2 l3 l4 l5 l6 l7 l8,
    Ascii.Ascii r1 r2 r3 r4 r5 r6 r7 r8 =>
    bool_cmp l1 r1 >>
    bool_cmp l2 r2 >>
    bool_cmp l3 r3 >>
    bool_cmp l4 r4 >>
    bool_cmp l5 r5 >>
    bool_cmp l6 r6 >>
    bool_cmp l7 r7 >>
    bool_cmp l8 r8
  end.

Lemma provided_comparison_chain_compopp :
  forall c1 c2 : comparison,
    CompOpp (c1 >> c2) = ((CompOpp c1) >> (CompOpp c2)).
Proof.
  intros c1 c2.
  destruct c1, c2; reflexivity.
Qed.

Lemma provided_deprecated_bool_cmp_antisym :
  forall l r : bool,
    deprecated_bool_cmp r l = CompOpp (deprecated_bool_cmp l r).
Proof.
  intros l r.
  destruct l, r; reflexivity.
Qed.

Lemma provided_bool_cmp_deprecated_bool_cmp :
  forall l r : bool,
    bool_cmp l r = deprecated_bool_cmp l r.
Proof.
  intros l r.
  destruct l, r; reflexivity.
Qed.

Lemma provided_bool_cmp_antisym :
  forall l r : bool,
    bool_cmp r l = CompOpp (bool_cmp l r).
Proof.
  intros l r.
  repeat rewrite provided_bool_cmp_deprecated_bool_cmp.
  apply provided_deprecated_bool_cmp_antisym.
Qed.

Lemma provided_deprecated_ascii_cmp_antisym :
  forall l r : Ascii.ascii,
    deprecated_ascii_cmp r l = CompOpp (deprecated_ascii_cmp l r).
Proof.
  intros [l1 l2 l3 l4 l5 l6 l7 l8] [r1 r2 r3 r4 r5 r6 r7 r8].
  simpl.
  repeat rewrite provided_comparison_chain_compopp.
  repeat rewrite <- provided_bool_cmp_antisym.
  reflexivity.
Qed.

Lemma provided_ascii_cmp_deprecated_ascii_cmp :
  forall l r : Ascii.ascii,
    ascii_cmp l r = deprecated_ascii_cmp l r.
Proof.
  intros [l1 l2 l3 l4 l5 l6 l7 l8] [r1 r2 r3 r4 r5 r6 r7 r8].
  simpl.
  repeat rewrite provided_bool_cmp_deprecated_bool_cmp.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma provided_ascii_cmp_antisym :
  forall l r : Ascii.ascii,
    ascii_cmp r l = CompOpp (ascii_cmp l r).
Proof.
  intros l r.
  repeat rewrite provided_ascii_cmp_deprecated_ascii_cmp.
  apply provided_deprecated_ascii_cmp_antisym.
Qed.

End CoqLoad_75b0c6fe17ef.
