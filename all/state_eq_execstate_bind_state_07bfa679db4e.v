(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: execState_bind_state_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_07bfa679db4e.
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

Lemma bind_state_assoc :
  forall a b cT (c : state a) (k1 : a -> state b) (k2 : b -> state cT) s,
    runState (bind_state (bind_state c k1) k2) s =
    runState (bind_state c (fun x => bind_state (k1 x) k2)) s.
Proof.
  intros a b cT c k1 k2 s.
  unfold bind_state.
  simpl.
  destruct (runState c s) as [x s1].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma execState_bind_state_assoc :
  forall a b cT (c : state a) (k1 : a -> state b) (k2 : b -> state cT) s,
    execState (bind_state (bind_state c k1) k2) s =
    execState (bind_state c (fun x => bind_state (k1 x) k2)) s.
Proof.
  intros a b cT c k1 k2 s.
  unfold execState.
  rewrite bind_state_assoc.
  reflexivity.
Qed.

End PureState.
End CoqLoad_07bfa679db4e.
