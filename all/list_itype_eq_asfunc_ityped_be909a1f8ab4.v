(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_be909a1f8ab4.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_eq :
  forall ps (i j : itype ps) F,
    i = j ->
    @itypeD ps i F = @itypeD ps j F.
Proof.
  intros.
  subst.
  reflexivity.
Qed.

End CoqLoad_be909a1f8ab4.
