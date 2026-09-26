(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_56_theories_Structures_MonadCont.v
   Target lemma: callCCM_pass_through_with_dead_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3634b121ced5.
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

Lemma fun_eta :
  forall (A B : Type) (f : A -> B),
    (fun x => f x) = f.
Proof.
  intros A B f.
  apply functional_extensionality.
  intro x.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma callCCM_pass_through_with_dead_code :
  forall (R A B : Type) (m : ContM R A) (f : B -> ContM R A),
    @callCCM R A B (fun k => bindM m (fun x => bindM (k x) f)) = m.
Proof.
  intros R A B m f.
  unfold callCCM, bindM.
  apply functional_extensionality.
  intro k.
  cbn.
  change (m (fun x : A => k x) = m k).
  now rewrite (fun_eta A R k).
Qed.

End CoqLoad_3634b121ced5.
