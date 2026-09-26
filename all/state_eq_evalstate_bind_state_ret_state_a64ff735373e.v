(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: evalState_bind_state_ret_state_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a64ff735373e.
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

Lemma bind_state_ret_state_r :
  forall a (c : state a) s,
    runState (bind_state c ret_state) s = runState c s.
Proof.
  intros a c s.
  unfold bind_state, ret_state.
  simpl.
  destruct (runState c s) as [x s1].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma evalState_bind_state_ret_state_r :
  forall a (c : state a) s,
    evalState (bind_state c ret_state) s = evalState c s.
Proof.
  intros a c s.
  unfold evalState.
  rewrite bind_state_ret_state_r.
  reflexivity.
Qed.

End PureState.
End CoqLoad_a64ff735373e.
