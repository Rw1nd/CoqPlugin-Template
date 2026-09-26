(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_32_theories_Programming_Show.v
   Target lemma: string_append_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a1a29362ba2a.
From Coq Require Ascii.

From Coq Require Import String.

From Coq.Program Require Import Wf.

From Coq Require Import BinPos.

From Coq Require Import ZArith.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Programming.Injection.

Require Import ExtLib.Programming.Show.

Require Import ExtLib.Data.Char.

Require Import ExtLib.Data.String.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Core.RelDec.

Import ShowNotation.

Import Ascii.

Import String.

Import ShowNotation.

From Coq Require Import List.

From Coq Require Import Arith.

From Coq Require Import Lia.

Import ListNotations.

Local Open Scope string_scope.


(* Extracted target lemma. *)
Lemma string_append_assoc :
  forall a b c : string, a ++ (b ++ c) = (a ++ b) ++ c.
Proof.
  induction a; simpl; intros; [reflexivity | now rewrite IHa].
Qed.

End CoqLoad_a1a29362ba2a.
