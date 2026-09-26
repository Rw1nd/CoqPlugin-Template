(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_Inj_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_359cd5b18303.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_Inj_inj :
  forall ps (T U : Type),
    @Inj ps T = @Inj ps U ->
    T = U.
Proof.
  intros.
  inversion H.
  reflexivity.
Qed.

End CoqLoad_359cd5b18303.
