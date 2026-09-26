(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: runState_pointwise_eq_from_projections
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d515501b0b3.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Monoid.

Section PureState.

Context {S : Type}.

Record state (t : Type) : Type :=
  mkState { runState : S -> (t * S)%type }.

Arguments mkState {t} _.

Arguments runState {t} _ _.

Definition evalState {t} (c : state t) (s : S) : t :=
  fst (runState c s).

Definition execState {t} (c : state t) (s : S) : S :=
  snd (runState c s).

Definition ret_state {t} (v : t) : state t :=
  mkState (fun s => (v, s)).

Definition bind_state {a b} (c : state a) (k : a -> state b) : state b :=
  mkState
    (fun s =>
       let '(x, s1) := runState c s in
       runState (k x) s1).

Lemma runState_reconstruct :
  forall t (c : state t) s,
    runState c s = (evalState c s, execState c s).
Proof.
  intros t c s.
  unfold evalState, execState.
  destruct (runState c s) as [x s1].
  reflexivity.
Qed.

Lemma runState_eq_from_projections :
  forall t (c1 c2 : state t) s,
    evalState c1 s = evalState c2 s ->
    execState c1 s = execState c2 s ->
    runState c1 s = runState c2 s.
Proof.
  intros t c1 c2 s Hev Hex.
  rewrite (runState_reconstruct t c1 s).
  rewrite (runState_reconstruct t c2 s).
  now rewrite Hev, Hex.
Qed.


(* Extracted target lemma. *)
Lemma runState_pointwise_eq_from_projections :
  forall t (c1 c2 : state t),
    (forall s, evalState c1 s = evalState c2 s) ->
    (forall s, execState c1 s = execState c2 s) ->
    forall s, runState c1 s = runState c2 s.
Proof.
  intros t c1 c2 Hev Hex s.
  apply runState_eq_from_projections.
  - apply Hev.
  - apply Hex.
Qed.

End PureState.
End CoqLoad_4d515501b0b3.
