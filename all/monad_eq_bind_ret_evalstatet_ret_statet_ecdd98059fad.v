(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_5_theories_Data_Monads_StateMonad.v
   Target lemma: evalStateT_ret_stateT
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ecdd98059fad.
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


(* Extracted target lemma. *)
Lemma evalStateT_ret_stateT :
  forall t (v : t) s,
    evalStateT (ret_stateT v) s = ret v.
Proof.
  intros t v s.
  unfold evalStateT, ret_stateT.
  simpl.
  rewrite (bind_ret_l ((t * S)%type) t (v, s) (fun p : (t * S)%type => ret (fst p))).
  reflexivity.
Qed.

End StateT_LeftIdentity.
End StateTransformer.
End CoqLoad_ecdd98059fad.
