(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_36_theories_Data_Monads_ContMonad.v
   Target lemma: contT_monad_right_identity
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c3922c45420.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.MonadTrans.

Require Import Coq.Logic.FunctionalExtensionality.

Set Implicit Arguments.

Record contT (R : Type) (M : Type -> Type) (A : Type) : Type := mkContT
{ runContT : (A -> M R) -> M R }.

Arguments contT R%type_scope M%function_scope A%type_scope.

Arguments mkContT {R}%type_scope {M}%function_scope {A}%type_scope _.

Arguments runContT {R}%type_scope {M}%function_scope {A}%type_scope _ _%function_scope.

Definition shiftT {M} {Monad_M : Monad M} {R} {A}
  (f : (A -> M R) -> contT R M R) : contT R M A :=
  mkContT (fun k => runContT (f k) ret).

Definition resetT {M} {Monad_M : Monad M} {R} {R'}
  (u : contT R M R) : contT R' M R :=
  mkContT (fun k => bind (runContT u ret) k).

Definition monad_left_identity {M : Type -> Type} (Monad_M : Monad M) : Prop :=
  forall (A B : Type) (x : A) (f : A -> M B),
    bind (ret x) f = f x.

Definition monad_right_identity {M : Type -> Type} (Monad_M : Monad M) : Prop :=
  forall (A : Type) (m : M A),
    bind m (@ret M Monad_M A) = m.

Definition monad_associativity {M : Type -> Type} (Monad_M : Monad M) : Prop :=
  forall (A B C : Type) (m : M A) (f : A -> M B) (g : B -> M C),
    bind (bind m f) g = bind m (fun x => bind (f x) g).

Definition contT_eq {R : Type} {M : Type -> Type} {A : Type}
  (u v : contT R M A) : Prop :=
  forall k, runContT u k = runContT v k.

Definition retT {R : Type} {M : Type -> Type} {A : Type} (a : A) : contT R M A :=
  mkContT (fun k => k a).

Definition bindT {R : Type} {M : Type -> Type} {A B : Type}
  (u : contT R M A) (f : A -> contT R M B) : contT R M B :=
  mkContT (fun k => runContT u (fun a => runContT (f a) k)).

Definition closeT {M : Type -> Type} {Monad_M : Monad M} {R : Type}
  (u : contT R M R) : M R :=
  runContT u ret.

Definition abortT {R : Type} {M : Type -> Type} {A : Type} (m : M R) : contT R M A :=
  mkContT (fun _ => m).

Definition dupT {M : Type -> Type} {Monad_M : Monad M} {R A : Type}
  (a1 a2 : A) : contT R M A :=
  mkContT (fun k => bind (k a1) (fun _ => k a2)).

Lemma contT_eq_leibniz :
  forall (R : Type) (M : Type -> Type) (A : Type)
         (u v : contT R M A),
    contT_eq u v ->
    u = v.
Proof.
  intros R M A [ru] [rv] H.
  simpl in H.
  assert (ru = rv).
  {
    apply functional_extensionality.
    intro k.
    apply H.
  }
  subst rv.
  reflexivity.
Qed.

Lemma runContT_continuation_extensional :
  forall (R : Type) (M : Type -> Type) (A : Type)
         (u : contT R M A) (k1 k2 : A -> M R),
    (forall a, k1 a = k2 a) ->
    runContT u k1 = runContT u k2.
Proof.
  intros R M A u k1 k2 H.
  assert (k1 = k2).
  {
    apply functional_extensionality.
    intro a.
    apply H.
  }
  subst k2.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma contT_monad_right_identity :
  forall (R : Type) (M : Type -> Type) (A : Type)
         (u : contT R M A),
    bindT u (retT (R:=R) (M:=M)) = u.
Proof.
  intros R M A u.
  apply contT_eq_leibniz.
  intro k.
  unfold bindT, retT.
  simpl.
  apply runContT_continuation_extensional.
  intro a.
  reflexivity.
Qed.

End CoqLoad_3c3922c45420.
