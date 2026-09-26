(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: execState_eq_snd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a8d672e10bf4.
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
Lemma execState_eq_snd :
  forall t (c : state t) s,
    execState c s = snd (runState c s).
Proof.
  reflexivity.
Qed.

End PureState.
End CoqLoad_a8d672e10bf4.
