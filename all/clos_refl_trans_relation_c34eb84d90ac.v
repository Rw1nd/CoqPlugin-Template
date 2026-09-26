(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_72_theories_Data_Pair.v
   Target lemma: clos_refl_trans_preserves
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c34eb84d90ac.
Require Import Coq.Relations.Relation_Definitions.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Tactics.Injection.

Require Import Coq.Relations.Relation_Operators.

Definition deterministic {A : Type} (Rel : relation A) : Prop :=
  forall x y z, Rel x y -> Rel x z -> y = z.


(* Extracted target lemma. *)
Lemma clos_refl_trans_preserves :
  forall (A : Type) (Rel : relation A) (P : A -> Prop),
    (forall x y, Rel x y -> P x -> P y) ->
    forall x y, clos_refl_trans A Rel x y -> P x -> P y.
Proof.
  intros A Rel P Hpres x y Hxy.
  induction Hxy as [x y Hxy|x|x y z Hxy IHxy Hyz IHyz].
  - intros Hx. eapply Hpres; eauto.
  - intros Hx. exact Hx.
  - intros Hx. apply IHyz. apply IHxy. exact Hx.
Qed.

End CoqLoad_c34eb84d90ac.
