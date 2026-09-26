(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: runState_deterministic
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4ab3ac4bab61.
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
Lemma runState_deterministic :
  forall t (c : state t) s v1 s1 v2 s2,
    runState c s = (v1, s1) ->
    runState c s = (v2, s2) ->
    v1 = v2 /\ s1 = s2.
Proof.
  intros t c s v1 s1 v2 s2 H1 H2.
  rewrite H1 in H2.
  inversion H2.
  subst.
  split; reflexivity.
Qed.

End PureState.
End CoqLoad_4ab3ac4bab61.
