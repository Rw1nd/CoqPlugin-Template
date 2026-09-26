(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Sig
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fd67dbf2fb5c.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Sig :
  forall ps (t : Type) (f : t -> itype ps) F,
    @itypeD ps (@Sig ps t f) F =
    @under _ _ (fun App => @sigT t (fun x' => App _ (@itypeD ps (f x') F))).
Proof.
  reflexivity.
Qed.

End CoqLoad_fd67dbf2fb5c.
