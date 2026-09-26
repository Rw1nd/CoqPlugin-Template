(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: evalState_property
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5dafa2c80d0e.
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


(* Extracted target lemma. *)
Lemma evalState_property :
  forall t (c : state t) (R : S -> t -> Prop),
    (forall s v s1, runState c s = (v, s1) -> R s v) ->
    forall s, R s (evalState c s).
Proof.
  intros t c R HR s.
  apply (HR s (evalState c s) (execState c s)).
  apply runState_reconstruct.
Qed.

End PureState.
End CoqLoad_5dafa2c80d0e.
