(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_34_theories_Core_RelDec.v
   Target lemma: rel_dec_true_false_contra
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f53c1519bc2.
Require Import Coq.Bool.Bool.

Require Import Coq.Classes.RelationClasses.

Require Coq.Setoids.Setoid.

Class RelDec (T : Type) (equ : T -> T -> Prop) : Type :=
{
  rel_dec : T -> T -> bool
}.

Class RelDec_Correct (T : Type) (equ : T -> T -> Prop) (ED : RelDec T equ) : Prop :=
{
  rel_dec_correct : forall x y : T, rel_dec x y = true <-> equ x y
}.

Definition RelDec_from_dec
  {T : Type} {R : T -> T -> Prop}
  (f : forall a b : T, {R a b} + {~ R a b}) : RelDec T R :=
{|
  rel_dec :=
    fun a b =>
      match f a b with
      | left _ => true
      | right _ => false
      end
|}.

Definition eq_dec {T : Type} {ED : RelDec T (@eq T)} := rel_dec.

Section RelDec_Properties.

Context {T : Type} {R : T -> T -> Prop} {ED : RelDec T R}.

Context {EDC : RelDec_Correct T R ED}.


(* Extracted target lemma. *)
Theorem rel_dec_true_false_contra :
    forall x y : T, rel_dec x y = true -> rel_dec x y = false -> False.
  Proof.
    intros x y Htrue Hfalse.
    rewrite Htrue in Hfalse.
    discriminate.
  Qed.

End RelDec_Properties.
End CoqLoad_8f53c1519bc2.
