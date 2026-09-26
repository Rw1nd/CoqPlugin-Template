(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Unit
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fd77d2965709.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Unit :
  forall ps (RecT : asFunc ps Type) k,
    @cases ps RecT (@Unit ps) k = k (const (unit : Type)).
Proof.
  intros.
  unfold Unit.
  reflexivity.
Qed.

End CoqLoad_fd77d2965709.
