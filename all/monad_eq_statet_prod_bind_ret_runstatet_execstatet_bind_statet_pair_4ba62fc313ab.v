(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: execStateT_bind_stateT_of_two_rets
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4ba62fc313ab.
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

End PureState.

Section StateTransformer.

Context {S : Type}.

Context {m : Type -> Type}.

Context {M : Monad m}.

Record stateT (t : Type) : Type :=
  mkStateT { runStateT : S -> m (t * S)%type }.

Arguments mkStateT {t} _.

Arguments runStateT {t} _ _.

Definition evalStateT {t} (c : stateT t) (s : S) : m t :=
  bind (runStateT c s) (fun x => ret (fst x)).

Definition execStateT {t} (c : stateT t) (s : S) : m S :=
  bind (runStateT c s) (fun x => ret (snd x)).

Definition ret_stateT {t} (v : t) : stateT t :=
  mkStateT (fun s => ret (v, s)).

Definition bind_stateT {a b} (c : stateT a) (k : a -> stateT b) : stateT b :=
  mkStateT
    (fun s =>
       bind (runStateT c s)
            (fun xs => runStateT (k (fst xs)) (snd xs))).

Section StateT_LeftIdentity.

Hypothesis bind_ret_l :
  forall A B (x : A) (f : A -> m B),
    bind (ret x) f = f x.

Lemma execStateT_of_runStateT_ret :
  forall t (c : stateT t) s v s1,
    runStateT c s = ret (v, s1) ->
    execStateT c s = ret s1.
Proof.
  intros t c s v s1 H.
  unfold execStateT.
  rewrite H.
  rewrite (bind_ret_l ((t * S)%type) S (v, s1) (fun p : (t * S)%type => ret (snd p))).
  reflexivity.
Qed.

Lemma execStateT_bind_stateT_of_runStateT_ret :
  forall a b (c : stateT a) (k : a -> stateT b) s x s1,
    runStateT c s = ret (x, s1) ->
    execStateT (bind_stateT c k) s = execStateT (k x) s1.
Proof.
  intros a b c k s x s1 H.
  unfold execStateT, bind_stateT.
  simpl.
  rewrite H.
  rewrite (bind_ret_l ((a * S)%type) (b * S)%type (x, s1) (fun xs : (a * S)%type => runStateT (k (fst xs)) (snd xs))).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma execStateT_bind_stateT_of_two_rets :
  forall a b (c : stateT a) (k : a -> stateT b) s x s1 y s2,
    runStateT c s = ret (x, s1) ->
    runStateT (k x) s1 = ret (y, s2) ->
    execStateT (bind_stateT c k) s = ret s2.
Proof.
  intros a b c k s x s1 y s2 H1 H2.
  rewrite (execStateT_bind_stateT_of_runStateT_ret a b c k s x s1 H1).
  eapply execStateT_of_runStateT_ret.
  exact H2.
Qed.

End StateT_LeftIdentity.
End StateTransformer.
End CoqLoad_4ba62fc313ab.
