(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: converges_to_bind_gfix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c03a522d95d.
Require Import ExtLib.Structures.Monads.

Require Import BinPos.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import BinNat.

Require Import FunctionalExtensionality.

Inductive FixResult (T : Type) : Type :=
| Term : T -> FixResult T
| Diverge : FixResult T.

Inductive GFix (T : Type) : Type :=
| mkGFix { runGFix : N -> FixResult T }.

Arguments Term {T} _.

Arguments Diverge {T}.

Arguments mkGFix {T} _.

Definition runGFix {T : Type} (g : GFix T) : N -> FixResult T :=
  match g with
  | mkGFix f => f
  end.

Inductive FixResult_le (T : Type) : FixResult T -> FixResult T -> Prop :=
| FixResult_le_Diverge : forall r, FixResult_le T Diverge r
| FixResult_le_Term : forall v, FixResult_le T (Term v) (Term v).

Arguments FixResult_le {T} _ _.

Lemma FixResult_le_Term_inv :
  forall (T : Type) (v : T) (r : FixResult T),
    FixResult_le (Term v) r ->
    r = Term v.
Proof.
  intros T v r H.
  inversion H.
  reflexivity.
Qed.

Definition gfix_eq (T : Type) (g h : GFix T) : Prop :=
  forall n, runGFix g n = runGFix h n.

Definition converges_to (T : Type) (g : GFix T) (v : T) : Prop :=
  exists n, runGFix g n = Term v.

Definition converges (T : Type) (g : GFix T) : Prop :=
  exists v, converges_to T g v.

Definition diverges (T : Type) (g : GFix T) : Prop :=
  forall n, runGFix g n = Diverge.

Definition map_fixresult (A B : Type) (f : A -> B) (r : FixResult A) : FixResult B :=
  match r with
  | Term x => Term (f x)
  | Diverge => Diverge
  end.

Definition bind_fixresult (A B : Type) (r : FixResult A) (k : A -> FixResult B) : FixResult B :=
  match r with
  | Term x => k x
  | Diverge => Diverge
  end.

Definition ret_gfix (A : Type) (x : A) : GFix A :=
  mkGFix (fun _ => Term x).

Definition diverge_gfix (A : Type) : GFix A :=
  mkGFix (fun _ => Diverge).

Definition map_gfix (A B : Type) (f : A -> B) (g : GFix A) : GFix B :=
  mkGFix (fun n => map_fixresult A B f (runGFix g n)).

Definition bind_gfix (A B : Type) (g : GFix A) (k : A -> GFix B) : GFix B :=
  mkGFix (fun n => bind_fixresult A B (runGFix g n) (fun x => runGFix (k x) n)).

Definition monotone_result (T : Type) (g : GFix T) : Prop :=
  forall n m, (n <= m)%N -> FixResult_le (runGFix g n) (runGFix g m).

Lemma monotone_result_term_stable :
  forall (T : Type) (g : GFix T) (n m : N) (v : T),
    monotone_result T g ->
    (n <= m)%N ->
    runGFix g n = Term v ->
    runGFix g m = Term v.
Proof.
  intros T g n m v Hmono Hnm Hrun.
  specialize (Hmono n m Hnm).
  rewrite Hrun in Hmono.
  apply FixResult_le_Term_inv in Hmono.
  exact Hmono.
Qed.


(* Extracted target lemma. *)
Lemma converges_to_bind_gfix :
  forall (A B : Type) (g : GFix A) (k : A -> GFix B)
         (a : A) (b : B),
    monotone_result A g ->
    (forall x, monotone_result B (k x)) ->
    converges_to A g a ->
    converges_to B (k a) b ->
    converges_to B (bind_gfix A B g k) b.
Proof.
  intros A B g k a b Hg Hk [n Hn] [m Hm].
  exists (N.max n m).
  unfold bind_gfix.
  simpl.
  assert (Hgn : runGFix g (N.max n m) = Term a).
  {
    eapply monotone_result_term_stable.
    - exact Hg.
    - apply N.le_max_l.
    - exact Hn.
  }
  assert (Hkm : runGFix (k a) (N.max n m) = Term b).
  {
    eapply monotone_result_term_stable.
    - apply Hk.
    - apply N.le_max_r.
    - exact Hm.
  }
  rewrite Hgn.
  simpl.
  exact Hkm.
Qed.

End CoqLoad_7c03a522d95d.
