(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: evalState_bind_state_of_two_runs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_891e05a25a18.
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

Lemma evalState_of_runState :
  forall t (c : state t) s v s1,
    runState c s = (v, s1) ->
    evalState c s = v.
Proof.
  intros t c s v s1 H.
  unfold evalState.
  rewrite H.
  reflexivity.
Qed.

Lemma runState_bind_state :
  forall a b (c : state a) (k : a -> state b) s,
    runState (bind_state c k) s =
    let '(x, s1) := runState c s in
    runState (k x) s1.
Proof.
  reflexivity.
Qed.

Lemma evalState_bind_state :
  forall a b (c : state a) (k : a -> state b) s,
    evalState (bind_state c k) s =
    let '(x, s1) := runState c s in
    evalState (k x) s1.
Proof.
  intros a b c k s.
  unfold evalState.
  rewrite (runState_bind_state a b c k s).
  destruct (runState c s) as [x s1].
  simpl.
  reflexivity.
Qed.

Lemma evalState_bind_state_of_runState :
  forall a b (c : state a) (k : a -> state b) s x s1,
    runState c s = (x, s1) ->
    evalState (bind_state c k) s = evalState (k x) s1.
Proof.
  intros a b c k s x s1 H.
  rewrite evalState_bind_state.
  rewrite H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma evalState_bind_state_of_two_runs :
  forall a b (c : state a) (k : a -> state b) s x s1 y s2,
    runState c s = (x, s1) ->
    runState (k x) s1 = (y, s2) ->
    evalState (bind_state c k) s = y.
Proof.
  intros a b c k s x s1 y s2 H1 H2.
  rewrite (evalState_bind_state_of_runState a b c k s x s1 H1).
  eapply evalState_of_runState.
  exact H2.
Qed.

End PureState.
End CoqLoad_891e05a25a18.
