(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_56_theories_Structures_MonadCont.v
   Target lemma: captured_continuation_ignores_local_continuation
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c905434b2e9d.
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


(* Extracted target lemma. *)
Lemma captured_continuation_ignores_local_continuation :
  forall (R A B : Type) (k : A -> R) (x : A) (h1 h2 : B -> R),
    runContM ((fun a : A => fun _ : B -> R => k a) x) h1 =
    runContM ((fun a : A => fun _ : B -> R => k a) x) h2.
Proof.
  intros R A B k x h1 h2.
  reflexivity.
Qed.

End CoqLoad_c905434b2e9d.
