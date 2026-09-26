(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: execState_bind_state_ret_state_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1b4b6710c6b3.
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
Lemma execState_bind_state_ret_state_l :
  forall a b (v : a) (k : a -> state b) s,
    execState (bind_state (ret_state v) k) s = execState (k v) s.
Proof.
  reflexivity.
Qed.

End PureState.
End CoqLoad_1b4b6710c6b3.
