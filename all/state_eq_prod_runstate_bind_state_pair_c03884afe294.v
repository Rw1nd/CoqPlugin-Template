(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: runState_bind_state_postcondition
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c03884afe294.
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

Lemma runState_bind_state :
  forall a b (c : state a) (k : a -> state b) s,
    runState (bind_state c k) s =
    let '(x, s1) := runState c s in
    runState (k x) s1.
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma runState_bind_state_postcondition :
  forall a b (c : state a) (k : a -> state b)
         (P : S -> a -> S -> Prop) (Q : S -> b -> S -> Prop),
    (forall s x s1, runState c s = (x, s1) -> P s x s1) ->
    (forall s x s1 y s2, P s x s1 -> runState (k x) s1 = (y, s2) -> Q s y s2) ->
    forall s y s2,
      runState (bind_state c k) s = (y, s2) ->
      Q s y s2.
Proof.
  intros a b c k P Q Hc Hk s y s2 Hbind.
  destruct (runState c s) as [x s1] eqn:Hrun.
  rewrite runState_bind_state in Hbind.
  rewrite Hrun in Hbind.
  simpl in Hbind.
  pose proof (Hc s x s1 Hrun) as HP.
  eapply Hk.
  - exact HP.
  - exact Hbind.
Qed.

End PureState.
End CoqLoad_c03884afe294.
