(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: evalState_respects_runState
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_be951ccb5975.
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


(* Extracted target lemma. *)
Lemma evalState_respects_runState :
  forall t (c1 c2 : state t),
    (forall s, runState c1 s = runState c2 s) ->
    forall s, evalState c1 s = evalState c2 s.
Proof.
  intros t c1 c2 H s.
  unfold evalState.
  rewrite H.
  reflexivity.
Qed.

End PureState.
End CoqLoad_be951ccb5975.
