(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: pprod_eq_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c33b84beeaf0.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.

Lemma pprod_eq_by_components
  : forall (T U : Type) (p1 p2 : pprod T U),
    pfst p1 = pfst p2 ->
    psnd p1 = psnd p2 ->
    p1 = p2.
Proof.
  intros T U [x1 y1] [x2 y2] Hx Hy.
  simpl in Hx, Hy.
  subst.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma pprod_eq_iff
  : forall (T U : Type) (p1 p2 : pprod T U),
    p1 = p2 <-> pfst p1 = pfst p2 /\ psnd p1 = psnd p2.
Proof.
  intros T U p1 p2.
  split.
  - intro H.
    subst.
    split; reflexivity.
  - intros [Hf Hs].
    apply pprod_eq_by_components; assumption.
Qed.

End CoqLoad_c33b84beeaf0.
