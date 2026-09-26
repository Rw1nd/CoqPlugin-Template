(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_89_theories_Structures_MonadZero.v
   Target lemma: assert_then_assert_then_ret
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eede63ec4386.
Require Import ExtLib.Structures.Monad.

Class MonadZero (m : Type -> Type) : Type := {
  mzero : forall {T}, m T
}.

Definition assert {m : Type -> Type} `{Monad m} `{MonadZero m} (b : bool) : m unit :=
  if b then ret tt else mzero.

Class MonadLawsForAssert (m : Type -> Type) `{Monad m} : Prop := {
  bind_ret_law_for_assert :
    forall (A B : Type) (x : A) (k : A -> m B),
      bind (ret x) k = k x;
  bind_ret_r_law_for_assert :
    forall (A : Type) (c : m A),
      bind c (@ret m _ A) = c;
  bind_assoc_law_for_assert :
    forall (A B C : Type) (c : m A) (k : A -> m B) (h : B -> m C),
      bind (bind c k) h = bind c (fun x => bind (k x) h)
}.

Class MonadZeroLawsForAssert (m : Type -> Type) `{Monad m} `{MonadZero m} : Prop := {
  bind_mzero_l_law_for_assert :
    forall (A B : Type) (k : A -> m B),
      bind (@mzero m _ A) k = @mzero m _ B
}.

Section BasicAssertLemmas.

Context {m : Type -> Type}.

Context `{Monad m}.

Context `{MonadZero m}.

End BasicAssertLemmas.

Section MonadLawRestatements.

Context {m : Type -> Type}.

Context `{Monad m}.

Context `{MonadLawsForAssert m}.

End MonadLawRestatements.

Section MonadZeroLawRestatements.

Context {m : Type -> Type}.

Context `{Monad m}.

Context `{MonadZero m}.

Context (H_laws_for_assert : MonadLawsForAssert m).

Existing Instance H_laws_for_assert.

Context (H_zero_laws_for_assert : MonadZeroLawsForAssert m).

Existing Instance H_zero_laws_for_assert.

End MonadZeroLawRestatements.

Section BooleanHelperLemmas.

End BooleanHelperLemmas.

Section AssertBindLemmas.

Context {m : Type -> Type}.

Context `{Monad m}.

Context `{MonadZero m}.

Context (H_laws_for_assert : MonadLawsForAssert m).

Context (H_zero_laws_for_assert : MonadZeroLawsForAssert m).

Existing Instance H_laws_for_assert.

Existing Instance H_zero_laws_for_assert.

Lemma assert_bind_if :
  forall (T : Type) (b : bool) (k : unit -> m T),
    bind (assert b) k = if b then k tt else @mzero m _ T.
Proof.
  intros T [] k; simpl.
  - exact (H_laws_for_assert.(bind_ret_law_for_assert) unit T tt k).
  - exact (H_zero_laws_for_assert.(bind_mzero_l_law_for_assert) unit T k).
Qed.

Lemma assert_and :
  forall b1 b2 : bool,
    bind (assert b1) (fun _ => assert b2) = assert (andb b1 b2).
Proof.
  intros [] [];
  simpl.
  - rewrite bind_ret_law_for_assert.
    reflexivity.
  - rewrite bind_ret_law_for_assert.
    reflexivity.
  - apply bind_mzero_l_law_for_assert.
  - apply bind_mzero_l_law_for_assert.
Qed.


(* Extracted target lemma. *)
Lemma assert_then_assert_then_ret :
  forall (A : Type) (b1 b2 : bool) (x : A),
    bind (bind (assert b1) (fun _ => assert b2)) (fun _ => ret x) =
    if andb b1 b2 then ret x else @mzero m _ A.
Proof.
  intros A b1 b2 x.
  rewrite assert_and.
  rewrite assert_bind_if.
  reflexivity.
Qed.

End AssertBindLemmas.
End CoqLoad_eede63ec4386.
