(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_34_theories_Core_RelDec.v
   Target lemma: RelDec_from_dec_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f6046b8ed918.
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

End RelDec_Properties.

Section EqDec_Properties.

Context {T : Type} {ED : RelDec T (@eq T)}.

Context {EDC : RelDec_Correct T (@eq T) ED}.

End EqDec_Properties.

Section RelDec_from_dec_Properties.

Context {T : Type} {R : T -> T -> Prop}.

Variable f : forall a b : T, {R a b} + {~ R a b}.

Theorem RelDec_from_dec_true_iff :
    forall x y : T, @rel_dec _ _ (RelDec_from_dec f) x y = true <-> R x y.
  Proof.
    intros x y.
    unfold RelDec_from_dec.
    simpl.
    destruct (f x y) as [Hxy | Hxy].
    - split.
      + intro H.
        exact Hxy.
      + intro H.
        reflexivity.
    - split.
      + intro H.
        discriminate.
      + intro H.
        contradiction.
  Qed.


(* Extracted target lemma. *)
Theorem RelDec_from_dec_complete :
    forall x y : T, R x y -> @rel_dec _ _ (RelDec_from_dec f) x y = true.
  Proof.
    intros x y H.
    apply (proj2 (RelDec_from_dec_true_iff x y)).
    exact H.
  Qed.

End RelDec_from_dec_Properties.
End CoqLoad_f6046b8ed918.
