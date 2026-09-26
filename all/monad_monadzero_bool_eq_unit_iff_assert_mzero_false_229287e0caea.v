(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_89_theories_Structures_MonadZero.v
   Target lemma: assert_of_proposition_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_229287e0caea.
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

Lemma assert_if_false :
  forall b : bool,
    b = false ->
    assert b = @mzero m _ unit.
Proof.
  intros b Hb.
  destruct b; inversion Hb; reflexivity.
Qed.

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

End AssertBindLemmas.

Section AssertSuccessFailureLemmas.

Context {m : Type -> Type}.

Context `{Monad m}.

Context `{MonadZero m}.

Hypothesis ret_tt_neq_mzero :
  ret tt <> @mzero m _ unit.

End AssertSuccessFailureLemmas.

Section AssertPropositionLemmas.

Context {m : Type -> Type}.

Context `{Monad m}.

Context `{MonadZero m}.


(* Extracted target lemma. *)
Lemma assert_of_proposition_false :
  forall (P : Prop) (b : bool),
    (b = false <-> P) ->
    P ->
    assert b = @mzero m _ unit.
Proof.
  intros P b HP Hb.
  apply assert_if_false.
  apply (proj2 HP).
  exact Hb.
Qed.

End AssertPropositionLemmas.
End CoqLoad_229287e0caea.
