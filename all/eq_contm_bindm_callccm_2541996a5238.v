(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_56_theories_Structures_MonadCont.v
   Target lemma: bindM_after_callCCM_immediate_escape
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2541996a5238.
Require Import ExtLib.Structures.Monad.

Require Import Coq.Logic.FunctionalExtensionality.

Class Cont (m : Type -> Type) : Type := {
  callCC :
    forall a b,
      ((a -> m b) -> m a) -> m a
}.

Definition ContM (R : Type) (A : Type) : Type := (A -> R) -> R.

Definition runContM {R A} (m : ContM R A) : (A -> R) -> R := m.

Global Instance Monad_ContM (R : Type) : Monad (ContM R) := {
  ret := fun A x => fun k => k x;
  bind := fun A B m f => fun k => m (fun a => f a k)
}.

Global Instance Cont_ContM (R : Type) : Cont (ContM R) := {
  callCC := fun A B f => fun k => f (fun a => fun _ => k a) k
}.

Definition retM {R A} (x : A) : ContM R A :=
  @ret (ContM R) (Monad_ContM R) A x.

Definition bindM {R A B} (m : ContM R A) (f : A -> ContM R B) : ContM R B :=
  @bind (ContM R) (Monad_ContM R) A B m f.

Definition callCCM {R A B} (f : (A -> ContM R B) -> ContM R A) : ContM R A :=
  @callCC (ContM R) (Cont_ContM R) A B f.

Arguments runContM {R A} _ _.

Arguments retM {R A} _.

Arguments bindM {R A B} _ _.

Arguments callCCM {R A B} _.

Lemma bindM_retM_left_identity :
  forall (R A B : Type) (x : A) (f : A -> ContM R B),
    bindM (retM x) f = f x.
Proof.
  intros R A B x f.
  unfold bindM, retM.
  apply functional_extensionality.
  intro k.
  cbn.
  reflexivity.
Qed.

Lemma callCCM_immediate_escape :
  forall (R A : Type) (x : A),
    @callCCM R A A (fun k => k x) = retM x.
Proof.
  intros R A x.
  unfold callCCM, retM.
  apply functional_extensionality.
  intro k.
  cbn.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma bindM_after_callCCM_immediate_escape :
  forall (R A C : Type) (x : A) (f : A -> ContM R C),
    bindM (@callCCM R A A (fun k => k x)) f = f x.
Proof.
  intros R A C x f.
  rewrite (@callCCM_immediate_escape R A x).
  apply (@bindM_retM_left_identity R A C x f).
Qed.

End CoqLoad_2541996a5238.
