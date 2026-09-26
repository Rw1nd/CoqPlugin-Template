(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_32_theories_Programming_Show.v
   Target lemma: string_append_empty_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_63675e8b2aa1.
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
Lemma string_append_empty_l :
  forall s : string, "" ++ s = s.
Proof.
  reflexivity.
Qed.

End CoqLoad_63675e8b2aa1.
