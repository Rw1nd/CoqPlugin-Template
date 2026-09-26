(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: execState_exact
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54e8defa2de8.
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

Lemma execState_of_runState :
  forall t (c : state t) s v s1,
    runState c s = (v, s1) ->
    execState c s = s1.
Proof.
  intros t c s v s1 H.
  unfold execState.
  rewrite H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma execState_exact :
  forall t (c : state t) (u : S -> S),
    (forall s, exists v, runState c s = (v, u s)) ->
    forall s, execState c s = u s.
Proof.
  intros t c u H s.
  destruct (H s) as [v Hv].
  eapply execState_of_runState.
  exact Hv.
Qed.

End PureState.
End CoqLoad_54e8defa2de8.
