(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: runState_of_eval_exec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_502e1c3bd6eb.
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
Lemma runState_of_eval_exec :
  forall t (c : state t) s v s1,
    evalState c s = v ->
    execState c s = s1 ->
    runState c s = (v, s1).
Proof.
  intros t c s v s1 Hev Hex.
  rewrite (runState_reconstruct t c s).
  now rewrite Hev, Hex.
Qed.

End PureState.
End CoqLoad_502e1c3bd6eb.
